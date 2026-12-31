use serde::Deserialize;
use std::{
    collections::{HashMap, HashSet},
    fmt,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema: u32,
    product: Product,
    composition: Composition,
    activation: Activation,
    components: Vec<Component>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Product {
    id: String,
    targets: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Composition {
    services: Vec<String>,
    clients: Vec<String>,
    tools: Vec<String>,
    libraries: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Activation {
    required_contracts: Vec<RequiredContract>,
    required_interfaces: Vec<RequiredInterface>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RequiredContract {
    component: String,
    contract: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RequiredInterface {
    component: String,
    interface: String,
    version: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Component {
    id: String,
    project: String,
    version: String,
    revision: Option<String>,
    targets: Vec<String>,
    source: Source,
    artifacts: Vec<Artifact>,
    contracts: Vec<Contract>,
    interfaces: Vec<Interface>,
    requires: Vec<Requirement>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Source {
    Git { url: String },
    Workspace { path: String },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Artifact {
    id: String,
    kind: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Contract {
    id: String,
    proof: String,
}

#[derive(Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct Interface {
    id: String,
    version: u32,
    proof: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Requirement {
    component: String,
    interfaces: Vec<Interface>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Error(String);

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

// Ratconfig is pinned but ships neither a binary nor a linked library.
const UNSHIPPED: &[&str] = &["ratconfig"];

pub fn parse_and_validate(input: &str) -> Result<(), Error> {
    let manifest = parse(input)?;
    for target in &manifest.product.targets {
        check_shipped(&manifest, target, UNSHIPPED)?;
    }
    Ok(())
}

// Eon's approved platforms: each graph target with the Rust architecture and
// operating system that build it.
const TARGETS: [(&str, &str, &str); 2] = [
    ("x86_64-linux", "x86_64", "linux"),
    ("aarch64-darwin", "aarch64", "macos"),
];

/// This build's graph target, such as `x86_64-linux`; none outside Eon's platforms.
pub fn target() -> Option<&'static str> {
    TARGETS
        .iter()
        .find(|(_, arch, os)| (*arch, *os) == (std::env::consts::ARCH, std::env::consts::OS))
        .map(|(name, ..)| *name)
}

/// Reports the product and the components this build's target carries: first the whole
/// graph, then only shipped components after package omissions.
pub fn version_reports(input: &str, omitted: &[&str]) -> Result<(String, String), Error> {
    let target = target().ok_or_else(|| Error("unsupported build target".into()))?;
    target_reports(input, target, omitted)
}

/// The exact workspace, attachment and frame versions Venus consumes.
pub fn presentation_protocols(input: &str) -> Result<[u16; 3], Error> {
    let manifest = parse(input)?;
    let venus = manifest
        .components
        .iter()
        .find(|component| component.id == "venus")
        .ok_or_else(|| Error("missing Venus component".into()))?;
    let version = |component: &str, name: &str| {
        venus
            .requires
            .iter()
            .filter(|requirement| requirement.component == component)
            .flat_map(|requirement| &requirement.interfaces)
            .find(|interface| interface.id == name)
            .and_then(|interface| u16::try_from(interface.version).ok())
            .ok_or_else(|| Error(format!("missing or invalid Venus {name} requirement")))
    };
    Ok([
        version("eon-workspace-protocol", "EONW")?,
        version("orbit", "ORBS")?,
        version("orbit", "ORBF")?,
    ])
}

fn target_reports(input: &str, target: &str, omitted: &[&str]) -> Result<(String, String), Error> {
    let manifest = parse(input)?;
    required(
        manifest.product.targets.iter().any(|name| name == target),
        "unsupported build target",
    )?;
    required(
        omitted
            .iter()
            .all(|id| manifest.composition.tools.iter().any(|tool| tool == id)),
        "an omitted component is not a composed tool",
    )?;
    let report = |omitted: &[&str]| {
        let mut lines = vec![format!("{} {target}", manifest.product.id)];
        lines.extend(
            manifest
                .components
                .iter()
                .filter(|component| component.targets.iter().any(|name| name == target))
                .filter(|component| !omitted.contains(&component.id.as_str()))
                .map(|component| {
                    format!(
                        "{} {} {} {target}",
                        component.id,
                        component.version,
                        component.revision.as_deref().unwrap_or("workspace"),
                    )
                }),
        );
        lines.join("\n")
    };
    let mut unshipped = omitted.to_vec();
    unshipped.extend_from_slice(UNSHIPPED);
    check_shipped(&manifest, target, &unshipped)?;
    Ok((report(&[]), report(&unshipped)))
}

fn check_shipped(manifest: &Manifest, target: &str, unshipped: &[&str]) -> Result<(), Error> {
    for component in &manifest.components {
        if unshipped.contains(&component.id.as_str())
            || !component.targets.iter().any(|name| name == target)
        {
            continue;
        }
        for need in &component.requires {
            required(
                !unshipped.contains(&need.component.as_str()),
                format!("{} requires omitted {}", component.id, need.component),
            )?;
        }
    }
    let activation = &manifest.activation;
    for id in activation
        .required_contracts
        .iter()
        .map(|r| &r.component)
        .chain(activation.required_interfaces.iter().map(|r| &r.component))
    {
        required(
            !unshipped.contains(&id.as_str()),
            format!("activation requires omitted {id}"),
        )?;
    }
    Ok(())
}

fn parse(input: &str) -> Result<Manifest, Error> {
    let decoded: serde_json::Value = serde_json::from_str(input)
        .map_err(|error| Error(format!("invalid manifest JSON: {error}")))?;
    // Deserialization errors can quote input, including credentials.
    let manifest = serde_json::from_str(input).map_err(|e| {
        if e.to_string().starts_with("missing field `") {
            return Error(format!("invalid manifest JSON: {e}"));
        }
        Error(format!(
            "invalid manifest JSON at line {} column {}",
            e.line(),
            e.column()
        ))
    })?;
    validate(&manifest)?;
    validate_strings(&decoded)?;
    Ok(manifest)
}

fn validate_strings(value: &serde_json::Value) -> Result<(), Error> {
    match value {
        serde_json::Value::String(value) => {
            required(
                value != "/nix/store" && !value.contains("/nix/store/"),
                "Nix store paths are resolved inputs, not component identity",
            )?;
            required(!value.contains('\0'), "manifest string contains NUL")
        }
        serde_json::Value::Array(values) => values.iter().try_for_each(validate_strings),
        serde_json::Value::Object(values) => values.values().try_for_each(validate_strings),
        _ => Ok(()),
    }
}

fn validate(manifest: &Manifest) -> Result<(), Error> {
    required(manifest.schema == 5, "unsupported manifest schema")?;
    required(token(&manifest.product.id), "invalid product id")?;
    required(
        !manifest.product.targets.is_empty(),
        "product has no targets",
    )?;
    let mut product_targets = HashSet::new();
    for target in &manifest.product.targets {
        required(
            product_targets.insert(target.as_str()),
            "duplicate product target",
        )?;
        required(
            TARGETS.iter().any(|(name, ..)| name == target),
            "unsupported product target",
        )?;
    }
    required(!manifest.components.is_empty(), "component set is empty")?;

    let mut components = HashMap::new();
    for component in &manifest.components {
        required(token(&component.id), "invalid component id")?;
        required(
            !component.project.trim().is_empty(),
            "missing component project",
        )?;
        required(
            !component.version.is_empty()
                && component.version.bytes().all(|b| b.is_ascii_graphic())
                && !component.version.contains("/nix/store"),
            format!(
                "{}: invalid version (use graphic ASCII without store paths)",
                component.id
            ),
        )?;
        required(!component.targets.is_empty(), "component has no targets")?;
        let mut targets = HashSet::new();
        for target in &component.targets {
            required(
                targets.insert(target.as_str()),
                "duplicate component target",
            )?;
            required(
                product_targets.contains(target.as_str()),
                "component target is not a product target",
            )?;
        }
        match &component.source {
            Source::Git { url } => {
                required(
                    component.revision.as_deref().is_some_and(revision),
                    "invalid component revision",
                )?;
                required(
                    git_url(url),
                    format!(
                        "{}: invalid HTTPS Git repository (need host and .git path without credentials, query or fragment)",
                        component.id
                    ),
                )?;
            }
            // The repository revision identifies in-tree components.
            Source::Workspace { path } => {
                required(
                    component.revision.is_none(),
                    "workspace component cannot carry a revision",
                )?;
                required(
                    path.split('/').all(token),
                    "invalid workspace component path",
                )?;
            }
        }
        required(
            !component.artifacts.is_empty(),
            "component has no artifacts",
        )?;

        let mut artifacts = HashSet::new();
        for artifact in &component.artifacts {
            required(
                artifacts.insert(artifact.id.as_str()),
                "duplicate artifact id",
            )?;
            required(token(&artifact.id), "invalid artifact id")?;
            required(
                matches!(artifact.kind.as_str(), "file" | "cargo-package"),
                "unsupported artifact kind",
            )?;
        }

        let mut contracts = HashSet::new();
        for contract in &component.contracts {
            required(
                contracts.insert(contract.id.as_str()),
                "duplicate contract id",
            )?;
            required(token(&contract.id), "invalid contract id")?;
            required(revision(&contract.proof), "invalid contract proof")?;
        }

        let mut interfaces = HashSet::new();
        for interface in &component.interfaces {
            required(interface.version > 0, "invalid interface version")?;
            required(
                interfaces.insert(interface.id.as_str()),
                format!("{}: duplicate interface {}", component.id, interface.id),
            )?;
            required(token(&interface.id), "invalid interface id")?;
            required(revision(&interface.proof), "invalid interface proof")?;
        }

        let mut requirements = HashSet::new();
        for requirement in &component.requires {
            required(
                requirements.insert(requirement.component.as_str()),
                "duplicate component requirement",
            )?;
            required(
                requirement.component != component.id,
                "component cannot require itself",
            )?;
            required(
                !requirement.interfaces.is_empty(),
                "component requirement has no interfaces",
            )?;
            let mut required_interfaces = HashSet::new();
            for interface in &requirement.interfaces {
                required(interface.version > 0, "invalid required interface version")?;
                required(
                    required_interfaces.insert(interface.id.as_str()),
                    format!(
                        "{}: duplicate required interface {}",
                        component.id, interface.id
                    ),
                )?;
                required(token(&interface.id), "invalid required interface id")?;
                required(
                    revision(&interface.proof),
                    "invalid required interface proof",
                )?;
            }
        }

        required(
            components
                .insert(component.id.as_str(), component)
                .is_none(),
            "duplicate component id",
        )?;
    }

    let roles = [
        ("service", &manifest.composition.services),
        ("client", &manifest.composition.clients),
        ("tool", &manifest.composition.tools),
        ("library", &manifest.composition.libraries),
    ];
    let mut component_roles = HashMap::new();
    for (role, members) in roles {
        required(!members.is_empty(), format!("composition has no {role}s"))?;
        for id in members {
            required(
                components.contains_key(id.as_str()),
                "role references missing component",
            )?;
            required(
                component_roles.insert(id.as_str(), role).is_none(),
                "component has multiple roles",
            )?;
        }
    }
    required(
        component_roles.len() == components.len(),
        "component has no composition role",
    )?;

    for component in &manifest.components {
        let role = component_roles[component.id.as_str()];
        if role != "library" {
            required(
                component
                    .artifacts
                    .iter()
                    .any(|artifact| artifact.kind == "file"),
                "executable component has no file artifact",
            )?;
        }
        // Services, clients and libraries make up the product; only a tool may
        // be unavailable on one of its targets.
        if role != "tool" {
            required(
                component.targets.len() == product_targets.len(),
                format!("{role} lacks a product target"),
            )?;
        }
        if role == "client" {
            required(
                component.requires.iter().any(|requirement| {
                    component_roles.get(requirement.component.as_str()) == Some(&"service")
                }),
                "client has no service requirement",
            )?;
        }

        for requirement in &component.requires {
            let target = components
                .get(requirement.component.as_str())
                .ok_or_else(|| Error("requirement references missing component".into()))?;
            required(
                component
                    .targets
                    .iter()
                    .all(|name| target.targets.contains(name)),
                "required component lacks a requiring component's target",
            )?;
            for interface in &requirement.interfaces {
                required(
                    target.interfaces.contains(interface),
                    "required interface is incompatible",
                )?;
            }
        }
    }

    required(
        !manifest.activation.required_contracts.is_empty(),
        "activation has no required contracts",
    )?;
    let mut required_contracts = HashSet::new();
    let activation_target = |component: &Component| {
        required(
            component.targets.len() == product_targets.len(),
            format!("{}: activation lacks a product target", component.id),
        )
    };
    for requirement in &manifest.activation.required_contracts {
        required(
            required_contracts.insert((
                requirement.component.as_str(),
                requirement.contract.as_str(),
            )),
            "duplicate activation contract",
        )?;
        let component = components
            .get(requirement.component.as_str())
            .ok_or_else(|| Error("activation contract references missing component".into()))?;
        activation_target(component)?;
        required(
            component
                .contracts
                .iter()
                .any(|contract| contract.id == requirement.contract),
            "activation references an unproved contract",
        )?;
    }

    required(
        !manifest.activation.required_interfaces.is_empty(),
        "activation has no required interfaces",
    )?;
    let mut required_interfaces = HashSet::new();
    for requirement in &manifest.activation.required_interfaces {
        required(
            required_interfaces.insert((
                requirement.component.as_str(),
                requirement.interface.as_str(),
            )),
            format!(
                "{}: duplicate activation interface {}",
                requirement.component, requirement.interface
            ),
        )?;
        let component = components
            .get(requirement.component.as_str())
            .ok_or_else(|| Error("activation interface references missing component".into()))?;
        activation_target(component)?;
        required(
            component.interfaces.iter().any(|interface| {
                interface.id == requirement.interface && interface.version == requirement.version
            }),
            "activation references an unproved interface",
        )?;
    }

    Ok(())
}

fn required(condition: bool, message: impl Into<String>) -> Result<(), Error> {
    condition.then_some(()).ok_or_else(|| Error(message.into()))
}

fn git_url(url: &str) -> bool {
    let Some((authority, path)) = url.strip_prefix("https://").and_then(|s| s.split_once('/'))
    else {
        return false;
    };
    let valid_host = if authority.starts_with('[') {
        authority.parse::<std::net::SocketAddrV6>().is_ok()
            || format!("{authority}:443")
                .parse::<std::net::SocketAddrV6>()
                .is_ok()
    } else {
        let (host, port) = authority.split_once(':').unwrap_or((authority, "443"));
        !host.trim_matches('.').is_empty()
            && host
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b".-_".contains(&b))
            && port.parse::<u16>().is_ok()
    };
    valid_host
        && !url.contains(['?', '#'])
        && !url.contains(|c: char| c.is_whitespace() || c.is_control() || c == '\\')
        && path
            .rsplit('/')
            .next()
            .is_some_and(|name| name != ".git" && name.ends_with(".git"))
}

fn revision(value: &str) -> bool {
    value.len() == 40
        && value
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        && value.bytes().any(|byte| byte != b'0')
}

fn token(value: &str) -> bool {
    !value.is_empty()
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'))
}

#[cfg(test)]
mod tests {
    use super::{parse_and_validate, target_reports, version_reports};
    use serde_json::Value;

    const CANONICAL: &str = include_str!("../../../../components/eon-v5.json");

    fn component_mut<'a>(manifest: &'a mut Value, id: &str) -> &'a mut Value {
        manifest["components"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|component| component["id"] == id)
            .unwrap()
    }

    fn rejected(expected: &str, manifest: &Value) {
        let input = serde_json::to_string(manifest).unwrap();
        let actual = parse_and_validate(&input).unwrap_err().to_string();
        assert_eq!(actual, expected);
    }

    #[test]
    fn canonical_manifest_is_valid() {
        parse_and_validate(CANONICAL).unwrap();
        for target in ["x86_64-linux", "aarch64-darwin"] {
            target_reports(CANONICAL, target, &["helix"]).unwrap();
        }
        let mut graph: Value = serde_json::from_str(CANONICAL).unwrap();
        component_mut(&mut graph, "helix")["version"] = "!1.0+git~".into();
        parse_and_validate(&graph.to_string()).unwrap();
    }

    #[test]
    fn unusable_entries_are_rejected() {
        use serde_json::json;

        let base: Value = serde_json::from_str(CANONICAL).unwrap();
        let mut failures = Vec::new();
        let mut check = |graph: &Value, omitted: &[&str], expected: &str| {
            let result = target_reports(&graph.to_string(), "x86_64-linux", omitted);
            let error = result.err().map(|e| e.to_string()).unwrap_or_default();
            assert!(!error.contains("secret") && !error.contains("https://"));
            if !error.contains(expected) {
                failures.push(format!("expected {expected}, got {error:?}"));
            }
        };
        for version in ["", "a b", "a\nb", "a\x1b", "a\0", "é", "a/nix/storeX"] {
            let mut graph = base.clone();
            component_mut(&mut graph, "helix")["version"] = version.into();
            check(&graph, &[], "helix: invalid version");
        }
        for address in [
            "host/.git",
            "/repo.git",
            ":443/repo.git",
            "?query/repo.git",
            "host/?repo.git",
            "host/#repo.git",
            "example.org/repo.git?access_token=secret",
            "example.org/repo.git#secret",
            "secret@example.org/repo.git",
            "bad host/repo.git",
            "host:bad/repo.git",
            "secret@[::1]/repo.git",
            "secret:password@host/repo.git",
        ] {
            let mut graph = base.clone();
            component_mut(&mut graph, "anima")["source"]["url"] =
                format!("https://{address}").into();
            check(&graph, &[], "anima: invalid HTTPS Git");
        }
        let mut graph = base.clone();
        graph["schema"] = 0.into();
        check(&graph, &[], "unsupported manifest schema");
        let mut graph = base.clone();
        graph["composition"]["libraries"][0] = "helix".into();
        check(&graph, &[], "multiple roles");
        let mut graph = base.clone();
        component_mut(&mut graph, "orbit")["contracts"][0]["proof"] = "bad".into();
        check(&graph, &[], "invalid contract proof");
        let mut graph = base.clone();
        graph["activation"]["required_interfaces"][0]["version"] = 0.into();
        check(&graph, &[], "unproved interface");
        let mut graph = base.clone();
        component_mut(&mut graph, "orbit")["interfaces"][0]["version"] = 0.into();
        check(&graph, &[], "invalid interface version");

        let interface = json!({"id":"TEST","version":1,"proof":"1".repeat(40)});
        let mut provider = base.clone();
        let tool = component_mut(&mut provider, "helix");
        tool["contracts"] = json!([{"id":"TEST","proof":"1".repeat(40)}]);
        tool["interfaces"] = json!([interface]);
        for (field, entry) in [
            (
                "required_contracts",
                json!({"component":"helix","contract":"TEST"}),
            ),
            (
                "required_interfaces",
                json!({"component":"helix","interface":"TEST","version":1}),
            ),
        ] {
            let mut graph = provider.clone();
            graph["activation"][field] = json!([entry]);
            check(&graph, &["helix"], "activation requires omitted helix");
            component_mut(&mut graph, "helix")["targets"] = json!(["x86_64-linux"]);
            check(&graph, &[], "helix: activation lacks a product target");
        }
        for id in ["helix", "ratconfig"] {
            let mut graph = base.clone();
            component_mut(&mut graph, id)["interfaces"] = json!([interface]);
            component_mut(&mut graph, "anima")["requires"] =
                json!([{"component":id,"interfaces":[interface]}]);
            check(&graph, &["helix"], &format!("anima requires omitted {id}"));
        }
        let mut second = interface.clone();
        second["version"] = 2.into();
        let mut graph = provider.clone();
        component_mut(&mut graph, "helix")["interfaces"] = json!([interface, second]);
        check(&graph, &[], "helix: duplicate interface TEST");
        component_mut(&mut provider, "anima")["requires"] =
            json!([{"component":"helix","interfaces":[interface,second]}]);
        check(&provider, &[], "anima: duplicate required interface TEST");
        let mut graph = base;
        let entries = graph["activation"]["required_interfaces"]
            .as_array_mut()
            .unwrap();
        let mut other = entries[0].clone();
        other["version"] = 999.into();
        entries.push(other);
        check(&graph, &[], "orbit: duplicate activation interface");
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }

    #[test]
    fn standalone_validation_checks_unshipped_requirements() {
        let mut graph: Value = serde_json::from_str(CANONICAL).unwrap();
        let interfaces = serde_json::json!([{"id":"TEST","version":1,"proof":"1".repeat(40)}]);
        component_mut(&mut graph, "ratconfig")["interfaces"] = interfaces.clone();
        component_mut(&mut graph, "anima")["requires"] =
            serde_json::json!([{"component":"ratconfig","interfaces":interfaces}]);
        rejected("anima requires omitted ratconfig", &graph);
    }

    #[test]
    fn decoding_names_missing_fields_without_echoing_input() {
        let mut graph: Value = serde_json::from_str(CANONICAL).unwrap();
        let helix = component_mut(&mut graph, "helix");
        helix.as_object_mut().unwrap().remove("version");
        let message = |g: &Value| parse_and_validate(&g.to_string()).unwrap_err().to_string();
        let error = message(&graph);
        assert!(error.contains("missing field `version`"), "{error}");
        component_mut(&mut graph, "helix")["source"]["kind"] = "secret".into();
        component_mut(&mut graph, "helix")["version"] = "1".into();
        assert!(!message(&graph).contains("secret"));
    }

    #[test]
    fn removed_graph_fields_are_rejected() {
        let canonical: Value = serde_json::from_str(CANONICAL).unwrap();

        let mut path = canonical.clone();
        component_mut(&mut path, "orbit")["artifacts"][0]["path"] = "bin/other".into();
        assert!(parse_and_validate(&serde_json::to_string(&path).unwrap()).is_err());

        let mut launch = canonical.clone();
        component_mut(&mut launch, "orbit")["launch"] =
            serde_json::json!({ "artifact": "terminfo" });
        assert!(parse_and_validate(&serde_json::to_string(&launch).unwrap()).is_err());

        // A requirement names its target; the target alone carries the revision.
        let mut required_revision = canonical;
        component_mut(&mut required_revision, "venus")["requires"][0]["revision"] =
            Value::String("1".repeat(40));
        assert!(parse_and_validate(&serde_json::to_string(&required_revision).unwrap()).is_err());
    }

    #[test]
    fn presentation_protocols_come_from_the_validated_graph() {
        assert_eq!(
            super::presentation_protocols(CANONICAL).unwrap(),
            [54, 16, 3]
        );
        assert!(super::presentation_protocols("{}").is_err());
    }

    #[test]
    fn version_report_contains_identity_without_resolved_paths() {
        // A tool may be unavailable on one of the product's targets.
        let mut manifest: Value = serde_json::from_str(CANONICAL).unwrap();
        component_mut(&mut manifest, "codexbar")["targets"] = serde_json::json!(["x86_64-linux"]);
        let input = serde_json::to_string(&manifest).unwrap();
        let targets = manifest["product"]["targets"].as_array().unwrap();
        assert_eq!(targets, &["x86_64-linux", "aarch64-darwin"]);

        let mut reports = Vec::new();
        for target in targets.iter().map(|target| target.as_str().unwrap()) {
            let (report, composed) = target_reports(&input, target, &[]).unwrap();
            assert!(report.contains("\nratconfig "));
            assert_eq!(
                composed.lines().collect::<Vec<_>>(),
                report
                    .lines()
                    .filter(|line| !line.starts_with("ratconfig "))
                    .collect::<Vec<_>>()
            );
            let mut lines = report.lines();
            assert_eq!(
                lines.next().unwrap(),
                format!("{} {target}", manifest["product"]["id"].as_str().unwrap())
            );
            for component in manifest["components"].as_array().unwrap() {
                if component["targets"]
                    .as_array()
                    .unwrap()
                    .contains(&target.into())
                {
                    let mut identity = ["id", "version", "revision"]
                        .map(|key| component[key].as_str().unwrap_or("workspace"))
                        .to_vec();
                    identity.push(target);
                    assert_eq!(
                        lines.next().unwrap().split(' ').collect::<Vec<_>>(),
                        identity
                    );
                }
            }
            assert!(lines.next().is_none());
            reports.push(report);
        }
        assert!(reports[0].contains("\ncodexbar "));
        assert!(!reports[1].contains("\ncodexbar "));
        assert!(reports.contains(&version_reports(&input, &[]).unwrap().0));
        assert_eq!(
            target_reports(&input, "aarch64-linux", &[])
                .unwrap_err()
                .to_string(),
            "unsupported build target"
        );

        // A package that leaves a tool out reports the rest unchanged; only a
        // composed tool can be left out.
        let (whole, without_helix) = target_reports(&input, "x86_64-linux", &["helix"]).unwrap();
        assert_eq!(whole, reports[0]);
        let helix: Vec<_> = reports[0]
            .lines()
            .filter(|line| line.starts_with("helix "))
            .collect();
        assert_eq!(helix.len(), 1);
        assert_eq!(
            without_helix.lines().collect::<Vec<_>>(),
            reports[0]
                .lines()
                .filter(|line| *line != helix[0] && !line.starts_with("ratconfig "))
                .collect::<Vec<_>>()
        );
        for id in ["orbit", "eon-runtime", "nope"] {
            assert_eq!(
                target_reports(&input, "x86_64-linux", &[id])
                    .unwrap_err()
                    .to_string(),
                "an omitted component is not a composed tool",
                "{id}"
            );
        }
    }

    #[test]
    fn invalid_graphs_are_rejected() {
        let canonical: Value = serde_json::from_str(CANONICAL).unwrap();

        let mut missing_component = canonical.clone();
        missing_component["components"]
            .as_array_mut()
            .unwrap()
            .remove(0);
        rejected("role references missing component", &missing_component);

        let mut no_file_artifact = canonical.clone();
        component_mut(&mut no_file_artifact, "nushell")["artifacts"][0]["kind"] =
            "cargo-package".into();
        rejected(
            "executable component has no file artifact",
            &no_file_artifact,
        );

        let mut null_revision = canonical.clone();
        component_mut(&mut null_revision, "anima")["revision"] = Value::String("0".repeat(40));
        rejected("invalid component revision", &null_revision);

        let mut unpinned = canonical.clone();
        component_mut(&mut unpinned, "anima")
            .as_object_mut()
            .unwrap()
            .remove("revision");
        rejected("invalid component revision", &unpinned);

        let mut pinned_workspace = canonical.clone();
        component_mut(&mut pinned_workspace, "orbit")["revision"] = Value::String("1".repeat(40));
        rejected(
            "workspace component cannot carry a revision",
            &pinned_workspace,
        );

        for path in ["", "/orbit", "orbit/", "../orbit", "orbit/./src"] {
            let mut graph = canonical.clone();
            component_mut(&mut graph, "orbit")["source"]["path"] = Value::String(path.into());
            rejected("invalid workspace component path", &graph);
        }

        let mut bad_interface = canonical.clone();
        component_mut(&mut bad_interface, "venus")["requires"][0]["interfaces"][0]["version"] =
            Value::from(9);
        rejected("required interface is incompatible", &bad_interface);

        let mut resolved_path = canonical.clone();
        component_mut(&mut resolved_path, "helix")["project"] =
            Value::String("/nix/store/example/bin/hx".into());
        rejected(
            "Nix store paths are resolved inputs, not component identity",
            &resolved_path,
        );

        let mut nul_string = canonical.clone();
        component_mut(&mut nul_string, "helix")["project"] = Value::String("Helix\0".into());
        rejected("manifest string contains NUL", &nul_string);

        for path in [r"\u002fnix\/store\/escaped", r"\u002fnix\/store"] {
            let escaped_path = CANONICAL.replacen(
                "\"project\": \"Venus\"",
                &format!("\"project\": \"{path}\""),
                1,
            );
            assert!(!escaped_path.contains("/nix/store/"));
            assert!(parse_and_validate(&escaped_path).is_err());
        }

        let mut no_targets = canonical.clone();
        no_targets["product"]["targets"] = serde_json::json!([]);
        rejected("product has no targets", &no_targets);

        let mut duplicate_target = canonical.clone();
        duplicate_target["product"]["targets"] =
            serde_json::json!(["x86_64-linux", "x86_64-linux"]);
        rejected("duplicate product target", &duplicate_target);

        for target in ["aarch64-linux", "x86_64-darwin", ""] {
            let mut graph = canonical.clone();
            graph["product"]["targets"][1] = Value::String(target.into());
            rejected("unsupported product target", &graph);
        }

        let mut no_component_targets = canonical.clone();
        component_mut(&mut no_component_targets, "helix")["targets"] = serde_json::json!([]);
        rejected("component has no targets", &no_component_targets);

        let mut duplicate_component_target = canonical.clone();
        component_mut(&mut duplicate_component_target, "helix")["targets"] =
            serde_json::json!(["x86_64-linux", "x86_64-linux"]);
        rejected("duplicate component target", &duplicate_component_target);

        for target in ["aarch64-linux", "aarch64-darwin"] {
            let mut graph = canonical.clone();
            graph["product"]["targets"] = serde_json::json!(["x86_64-linux"]);
            for component in graph["components"].as_array_mut().unwrap() {
                component["targets"] = serde_json::json!(["x86_64-linux"]);
            }
            component_mut(&mut graph, "helix")["targets"][0] = Value::String(target.into());
            rejected("component target is not a product target", &graph);
        }

        for (id, role) in [
            ("orbit", "service"),
            ("venus", "client"),
            ("eon-runtime", "library"),
        ] {
            let mut graph = canonical.clone();
            component_mut(&mut graph, id)["targets"] = serde_json::json!(["x86_64-linux"]);
            rejected(&format!("{role} lacks a product target"), &graph);
        }

        let mut unavailable_requirement = canonical.clone();
        let interfaces =
            serde_json::json!([{ "id": "quota", "version": 1, "proof": "1".repeat(40) }]);
        let codexbar = component_mut(&mut unavailable_requirement, "codexbar");
        codexbar["interfaces"] = interfaces.clone();
        codexbar["targets"] = serde_json::json!(["x86_64-linux"]);
        component_mut(&mut unavailable_requirement, "helix")["requires"] =
            serde_json::json!([{ "component": "codexbar", "interfaces": interfaces }]);
        rejected(
            "required component lacks a requiring component's target",
            &unavailable_requirement,
        );

        let mut mutable_revision = canonical.clone();
        component_mut(&mut mutable_revision, "yazi")["revision"] = Value::String("v26.5.6".into());
        rejected("invalid component revision", &mutable_revision);

        let duplicate = CANONICAL.replacen(
            "{\n  \"schema\": 5,",
            "{\n  \"schema\": 5,\n  \"schema\": 5,",
            1,
        );
        assert!(parse_and_validate(&duplicate).is_err());
    }
}
