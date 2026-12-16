export const REPO_FULL_NAME = "com-junkawasaki/inc" as const;
export const ONTOLOGY_RID = "ri.ontology.main.ontology.com-junkawasaki-inc-v1" as const;
export const ONTOLOGY_NAMESPACE = "com.junkawasaki.incidencetheorylean" as const;
export const ONTOLOGY_API_NAME = "comJunkawasakiInc" as const;
export const ONTOLOGY_DISPLAY_NAME = "Theory of Incidence Ontology" as const;
export const ONTOLOGY_SUMMARY = "A formal ontology tracking Lean 4 proof artifacts, resonance relations, and dependent type-theoretic constructions from the incidence-theory formalization." as const;
export const INTERFACE_API_NAME = "gov.DomainGovernedArtifact" as const;
export const CROSS_ONTOLOGY_MODE = true as const;
export const ONTOLOGY_VERIFICATION_STATE = "hypothesis" as const;
export const CANONICAL_PARENT_OBJECT = "oac.SekaiShushuDomain" as const;
export const CANONICAL_PARENT_INTERFACE = "gov.DomainGovernedArtifact" as const;
export const IMPORTED_ONTOLOGY_REFS = ["west-manifest.governance-core (gov.DomainGovernedArtifact, gov.RepositoryAnchor)","itonami.oac.keisan.shushu (oac.SekaiShushuDomain)"] as const;
export const CROSS_ONTOLOGY_LINKS = [
  {
    "apiName": "incidenceTheoryLeanToRepositoryAnchor",
    "fromObject": "ResonanceRelation",
    "targetObject": "gov.RepositoryAnchor",
    "targetOntology": "west-manifest.governance-core",
    "foreignKey": "repositoryAnchorId"
  },
  {
    "apiName": "incidenceTheoryLeanToCanonicalParent",
    "fromObject": "ResonanceRelation",
    "targetObject": "oac.SekaiShushuDomain",
    "targetOntology": "itonami.oac.keisan.shushu",
    "foreignKey": "canonicalTargetId"
  }
] as const;
export const MD_DOCS_INDEXED = 27 as const;
export const SDK_PACKAGE_NAME = "@itonami/incidence-theory-lean-osdk/1" as const;
export const GREEN_CROSS_ADR = "ADR-2608130100" as const;
export const CREDENTIAL_CARDS_ADR = "ADR-0093" as const;
export const RESERVED_YATAVERSE_PORT = 8788 as const;

export const EXECUTION_MODES = ["VALIDATE_ONLY", "VALIDATE_AND_EXECUTE"] as const;
export type ExecutionMode = (typeof EXECUTION_MODES)[number];

export const GOVERNANCE_STATUSES = ["admitted", "passed", "recorded", "blocked"] as const;
export type GovernanceStatus = (typeof GOVERNANCE_STATUSES)[number];

export const OBJECT_TYPE_PRIMARY_KEYS = {
  "ResonanceRelation": "resonanceId",
  "LeanProofArtifact": "artifactId",
  "AxiomDeclaration": "axiomId",
  "DependentContext": "contextId",
  "CompletionClaim": "claimId",
  "TranslationPreservation": "translationId"
} as const;
export const ACTION_BINDINGS = {
  "verify-resonance-symmetry": {
    "objectType": "ResonanceRelation",
    "primaryKey": "resonanceId"
  },
  "audit-proof-completion": {
    "objectType": "CompletionClaim",
    "primaryKey": "claimId"
  },
  "register-dependent-context": {
    "objectType": "DependentContext",
    "primaryKey": "contextId"
  },
  "check-axiom-conservativity": {
    "objectType": "AxiomDeclaration",
    "primaryKey": "axiomId"
  },
  "validate-translation-hypotheses": {
    "objectType": "TranslationPreservation",
    "primaryKey": "translationId"
  }
} as const;
export type ActionApiName = keyof typeof ACTION_BINDINGS;
