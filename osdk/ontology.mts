import {
  type InterfaceType,
  type ObjectType,
  OntologyEntityTypeEnum,
  defineCreateObjectAction,
  defineLink,
  defineObject,
  importOntologyEntity,
  importSharedPropertyType,
} from "@osdk/maker";

const str = () => ({ type: "string" as const });
const int = () => ({ type: "integer" as const });
const dbl = () => ({ type: "double" as const });
const bool = () => ({ type: "boolean" as const });
const ts = () => ({ type: "timestamp" as const });

const oneOf = (values: readonly string[]) => ({
  type: "oneOf" as const,
  oneOf: values.map((value) => ({
    label: value,
    value: { type: "string" as const, string: value },
  })),
});

const reqStr = () => ({ customParameterType: "string" as const, required: true });
const reqInt = () => ({ customParameterType: "integer" as const, required: true });
const reqDbl = () => ({ customParameterType: "double" as const, required: true });
const reqBool = () => ({ customParameterType: "boolean" as const, required: true });
const reqTs = () => ({ customParameterType: "timestamp" as const, required: true });
const reqChoice = (values: readonly string[]) => ({
  customParameterType: "string" as const,
  required: true,
  allowedValues: oneOf(values),
});

// Canonical SharedPropertyTypes imported from com-junkawasaki/west-manifest governance-core (zero local duplication)
export const sptValidationDigest = importSharedPropertyType({
  apiName: "validationDigest",
  packageName: "gov",
  typeHint: "string",
});
export const sptExecutionMode = importSharedPropertyType({
  apiName: "executionMode",
  packageName: "gov",
  typeHint: "string",
});
export const sptEgressPermitted = importSharedPropertyType({
  apiName: "egressPermitted",
  packageName: "gov",
  typeHint: "boolean",
});
export const sptGovernanceStatus = importSharedPropertyType({
  apiName: "governanceStatus",
  packageName: "gov",
  typeHint: "string",
});

// Canonical InterfaceType imported from west-manifest.governance-core
export const extDomainGovernedArtifact = {
  __type: OntologyEntityTypeEnum.INTERFACE_TYPE,
  apiName: "gov.DomainGovernedArtifact",
  displayMetadata: {
    displayName: "DomainGovernedArtifact",
    description: "Canonical governed artifact interface imported from west-manifest governance-core.",
  },
  status: { type: "active" as const },
  extendsInterfaces: [],
  links: [],
  propertiesV2: {
    "gov.validationDigest": { required: true, sharedPropertyType: sptValidationDigest },
    "gov.executionMode": { required: true, sharedPropertyType: sptExecutionMode },
    "gov.egressPermitted": { required: true, sharedPropertyType: sptEgressPermitted },
    "gov.governanceStatus": { required: true, sharedPropertyType: sptGovernanceStatus },
  },
  propertiesV3: {
    "gov.validationDigest": { required: true, sharedPropertyType: sptValidationDigest },
    "gov.executionMode": { required: true, sharedPropertyType: sptExecutionMode },
    "gov.egressPermitted": { required: true, sharedPropertyType: sptEgressPermitted },
    "gov.governanceStatus": { required: true, sharedPropertyType: sptGovernanceStatus },
  },
} as const;
importOntologyEntity(extDomainGovernedArtifact as unknown as Parameters<typeof importOntologyEntity>[0]);

// Canonical parent ObjectTypes imported for cross-ontology defineLink
export const extRepositoryAnchor = {
  __type: OntologyEntityTypeEnum.OBJECT_TYPE,
  apiName: "gov.RepositoryAnchor",
  displayName: "Repository Anchor",
  pluralDisplayName: "Repository Anchors",
  primaryKeyPropertyApiName: "repoId",
  titlePropertyApiName: "repoId",
  properties: [
    { apiName: "repoId", type: "string", displayName: "Repository ID" },
    { apiName: "org", type: "string", displayName: "Owned Organization" },
    { apiName: "verificationState", type: "string", displayName: "Verification State" },
  ],
} as const;
importOntologyEntity(extRepositoryAnchor as unknown as Parameters<typeof importOntologyEntity>[0]);

export const extCanonicalParent = {
  __type: OntologyEntityTypeEnum.OBJECT_TYPE,
  apiName: "oac.SekaiShushuDomain",
  displayName: "Sekai Shushu Domain",
  pluralDisplayName: "Sekai Shushu Domains",
  primaryKeyPropertyApiName: "domainId",
  titlePropertyApiName: "domainId",
  properties: [
    { apiName: "domainId", type: "string", displayName: "Canonical Parent ID" },
    { apiName: "canonicalCode", type: "string", displayName: "Canonical Code" },
  ],
} as const;
importOntologyEntity(extCanonicalParent as unknown as Parameters<typeof importOntologyEntity>[0]);

const interfaceMapping = [
  {
    implements: extDomainGovernedArtifact as unknown as InterfaceType,
    propertyMapping: [
      { interfaceProperty: "gov.validationDigest", mapsTo: "validationDigest" },
      { interfaceProperty: "gov.executionMode", mapsTo: "executionMode" },
      { interfaceProperty: "gov.egressPermitted", mapsTo: "egressPermitted" },
      { interfaceProperty: "gov.governanceStatus", mapsTo: "governanceStatus" },
    ],
  },
];

export const objResonanceRelation = defineObject({
  apiName: "ResonanceRelation",
  displayName: "Resonance Relation",
  pluralDisplayName: "Resonance Relations",
  description: "A ternary resonance relation instance (i, j, k) where incidences i and j resonate with emergent mode k.",
  primaryKeyPropertyApiName: "resonanceId",
  titlePropertyApiName: "resonanceId",
  implementsInterfaces: interfaceMapping,
  properties: {
    resonanceId: str(),
    incidenceLeft: str(),
    incidenceRight: str(),
    emergentMode: str(),
    isSymmetric: bool(),
    isMultiValued: bool(),
    lastVerified: ts(),
    repositoryAnchorId: str(),
    canonicalTargetId: str(),
    ontologyVerificationState: str(),
    validationDigest: { type: "string" as const, sharedPropertyType: sptValidationDigest },
    executionMode: { type: "string" as const, sharedPropertyType: sptExecutionMode },
    egressPermitted: { type: "boolean" as const, sharedPropertyType: sptEgressPermitted },
    governanceStatus: { type: "string" as const, sharedPropertyType: sptGovernanceStatus },
    createdAt: ts(),
    updatedAt: ts(),
  },
});

export const objLeanProofArtifact = defineObject({
  apiName: "LeanProofArtifact",
  displayName: "Lean Proof Artifact",
  pluralDisplayName: "Lean Proof Artifacts",
  description: "A Lean 4 source file or proof module within the incidence-theory formalization.",
  primaryKeyPropertyApiName: "artifactId",
  titlePropertyApiName: "artifactId",
  implementsInterfaces: interfaceMapping,
  properties: {
    artifactId: str(),
    filePath: str(),
    proofStatus: str(),
    lineCount: int(),
    dependencyCount: int(),
    lastModified: ts(),
    resonanceId: str(),
    contextId: str(),
    claimId: str(),
    repositoryAnchorId: str(),
    canonicalTargetId: str(),
    ontologyVerificationState: str(),
    validationDigest: { type: "string" as const, sharedPropertyType: sptValidationDigest },
    executionMode: { type: "string" as const, sharedPropertyType: sptExecutionMode },
    egressPermitted: { type: "boolean" as const, sharedPropertyType: sptEgressPermitted },
    governanceStatus: { type: "string" as const, sharedPropertyType: sptGovernanceStatus },
    createdAt: ts(),
    updatedAt: ts(),
  },
});

export const objAxiomDeclaration = defineObject({
  apiName: "AxiomDeclaration",
  displayName: "Axiom Declaration",
  pluralDisplayName: "Axiom Declarations",
  description: "An axiom (A1 through A17) declared in the incidence-theory foundation.",
  primaryKeyPropertyApiName: "axiomId",
  titlePropertyApiName: "axiomId",
  implementsInterfaces: interfaceMapping,
  properties: {
    axiomId: str(),
    axiomLabel: str(),
    isFoundation: bool(),
    isConservative: bool(),
    statementHash: str(),
    lastAuditDate: ts(),
    repositoryAnchorId: str(),
    canonicalTargetId: str(),
    ontologyVerificationState: str(),
    validationDigest: { type: "string" as const, sharedPropertyType: sptValidationDigest },
    executionMode: { type: "string" as const, sharedPropertyType: sptExecutionMode },
    egressPermitted: { type: "boolean" as const, sharedPropertyType: sptEgressPermitted },
    governanceStatus: { type: "string" as const, sharedPropertyType: sptGovernanceStatus },
    createdAt: ts(),
    updatedAt: ts(),
  },
});

export const objDependentContext = defineObject({
  apiName: "DependentContext",
  displayName: "Dependent Context",
  pluralDisplayName: "Dependent Contexts",
  description: "A dependent type-theoretic context used in the scoped syntax and semantic substitution constructions.",
  primaryKeyPropertyApiName: "contextId",
  titlePropertyApiName: "contextId",
  implementsInterfaces: interfaceMapping,
  properties: {
    contextId: str(),
    contextName: str(),
    isCoherent: bool(),
    hasTargetInvariance: bool(),
    presheafCount: int(),
    creationDate: ts(),
    translationId: str(),
    repositoryAnchorId: str(),
    canonicalTargetId: str(),
    ontologyVerificationState: str(),
    validationDigest: { type: "string" as const, sharedPropertyType: sptValidationDigest },
    executionMode: { type: "string" as const, sharedPropertyType: sptExecutionMode },
    egressPermitted: { type: "boolean" as const, sharedPropertyType: sptEgressPermitted },
    governanceStatus: { type: "string" as const, sharedPropertyType: sptGovernanceStatus },
    createdAt: ts(),
    updatedAt: ts(),
  },
});

export const objCompletionClaim = defineObject({
  apiName: "CompletionClaim",
  displayName: "Completion Claim",
  pluralDisplayName: "Completion Claims",
  description: "A claim that a specific proof obligation or gap has been completed within the formalization.",
  primaryKeyPropertyApiName: "claimId",
  titlePropertyApiName: "claimId",
  implementsInterfaces: interfaceMapping,
  properties: {
    claimId: str(),
    claimText: str(),
    isVerified: bool(),
    verificationScore: dbl(),
    relatedAxioms: str(),
    submissionDate: ts(),
    axiomId: str(),
    repositoryAnchorId: str(),
    canonicalTargetId: str(),
    ontologyVerificationState: str(),
    validationDigest: { type: "string" as const, sharedPropertyType: sptValidationDigest },
    executionMode: { type: "string" as const, sharedPropertyType: sptExecutionMode },
    egressPermitted: { type: "boolean" as const, sharedPropertyType: sptEgressPermitted },
    governanceStatus: { type: "string" as const, sharedPropertyType: sptGovernanceStatus },
    createdAt: ts(),
    updatedAt: ts(),
  },
});

export const objTranslationPreservation = defineObject({
  apiName: "TranslationPreservation",
  displayName: "Translation Preservation",
  pluralDisplayName: "Translation Preservations",
  description: "A record of a translation between incidence structures that preserves or reflects structure.",
  primaryKeyPropertyApiName: "translationId",
  titlePropertyApiName: "translationId",
  implementsInterfaces: interfaceMapping,
  properties: {
    translationId: str(),
    sourceStructure: str(),
    targetStructure: str(),
    preservesIncidence: bool(),
    preservesResonance: bool(),
    hypothesisCount: int(),
    repositoryAnchorId: str(),
    canonicalTargetId: str(),
    ontologyVerificationState: str(),
    validationDigest: { type: "string" as const, sharedPropertyType: sptValidationDigest },
    executionMode: { type: "string" as const, sharedPropertyType: sptExecutionMode },
    egressPermitted: { type: "boolean" as const, sharedPropertyType: sptEgressPermitted },
    governanceStatus: { type: "string" as const, sharedPropertyType: sptGovernanceStatus },
    createdAt: ts(),
    updatedAt: ts(),
  },
});

export const linkResonanceInvolvesArtifact = defineLink({
  apiName: "resonanceInvolvesArtifact",
  one: {
    object: objResonanceRelation,
    metadata: {
      apiName: "proofArtifacts",
      displayName: "proofArtifacts",
      pluralDisplayName: "proofArtifacts",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objLeanProofArtifact,
    metadata: {
      apiName: "resonanceRelations",
      displayName: "resonanceRelations",
      pluralDisplayName: "resonanceRelations",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "resonanceId",
});

export const linkAxiomSupportsClaim = defineLink({
  apiName: "axiomSupportsClaim",
  one: {
    object: objAxiomDeclaration,
    metadata: {
      apiName: "supportedClaims",
      displayName: "supportedClaims",
      pluralDisplayName: "supportedClaims",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objCompletionClaim,
    metadata: {
      apiName: "supportingAxioms",
      displayName: "supportingAxioms",
      pluralDisplayName: "supportingAxioms",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "axiomId",
});

export const linkContextContainsArtifact = defineLink({
  apiName: "contextContainsArtifact",
  one: {
    object: objDependentContext,
    metadata: {
      apiName: "containedArtifacts",
      displayName: "containedArtifacts",
      pluralDisplayName: "containedArtifacts",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objLeanProofArtifact,
    metadata: {
      apiName: "containingContexts",
      displayName: "containingContexts",
      pluralDisplayName: "containingContexts",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "contextId",
});

export const linkTranslationMapsContext = defineLink({
  apiName: "translationMapsContext",
  one: {
    object: objTranslationPreservation,
    metadata: {
      apiName: "mappedContexts",
      displayName: "mappedContexts",
      pluralDisplayName: "mappedContexts",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objDependentContext,
    metadata: {
      apiName: "sourceTranslations",
      displayName: "sourceTranslations",
      pluralDisplayName: "sourceTranslations",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "translationId",
});

export const linkClaimAuditsArtifact = defineLink({
  apiName: "claimAuditsArtifact",
  one: {
    object: objCompletionClaim,
    metadata: {
      apiName: "auditedArtifacts",
      displayName: "auditedArtifacts",
      pluralDisplayName: "auditedArtifacts",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objLeanProofArtifact,
    metadata: {
      apiName: "auditingClaims",
      displayName: "auditingClaims",
      pluralDisplayName: "auditingClaims",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "claimId",
});

export const linkToRepositoryAnchor = defineLink({
  apiName: "incidenceTheoryLeanToRepositoryAnchor",
  one: {
    object: extRepositoryAnchor as unknown as ObjectType,
    metadata: {
      apiName: "incidenceTheoryLeanGovernedRecords",
      displayName: "incidenceTheoryLeanGovernedRecords",
      pluralDisplayName: "incidenceTheoryLeanGovernedRecords",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objResonanceRelation,
    metadata: {
      apiName: "repositoryAnchor",
      displayName: "repositoryAnchor",
      pluralDisplayName: "repositoryAnchor",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "repositoryAnchorId",
});

export const linkToCanonicalParent = defineLink({
  apiName: "incidenceTheoryLeanToCanonicalParent",
  one: {
    object: extCanonicalParent as unknown as ObjectType,
    metadata: {
      apiName: "incidenceTheoryLeanDomainItems",
      displayName: "incidenceTheoryLeanDomainItems",
      pluralDisplayName: "incidenceTheoryLeanDomainItems",
      visibility: "NORMAL",
    },
  },
  toMany: {
    object: objResonanceRelation,
    metadata: {
      apiName: "canonicalDomain",
      displayName: "canonicalDomain",
      pluralDisplayName: "canonicalDomain",
      visibility: "NORMAL",
    },
  },
  manyForeignKeyProperty: "canonicalTargetId",
});

export const actionVerifyResonanceSymmetry = defineCreateObjectAction({
  objectType: objResonanceRelation,
  apiName: "verify-resonance-symmetry",
  displayName: "Verify Resonance Symmetry",
  description: "Runs the ResonanceSpec check to confirm that a resonance relation satisfies the symmetric physical law.",
  status: "active",
  parameterConfiguration: {
    resonanceId: reqStr(),
    incidenceLeft: reqStr(),
    incidenceRight: reqStr(),
    emergentMode: reqStr(),
    egressPermitted: reqBool(),
    executionMode: reqChoice(["VALIDATE_ONLY", "VALIDATE_AND_EXECUTE"]),
    validationDigest: reqStr(),
    governanceStatus: reqChoice(["admitted", "passed", "recorded", "blocked"]),
    createdAt: reqTs(),
  },
});

export const actionAuditProofCompletion = defineCreateObjectAction({
  objectType: objCompletionClaim,
  apiName: "audit-proof-completion",
  displayName: "Audit Proof Completion",
  description: "Executes the completion audit pipeline to verify whether a proof obligation gap has been closed.",
  status: "active",
  parameterConfiguration: {
    claimId: reqStr(),
    claimText: reqStr(),
    isVerified: reqBool(),
    verificationScore: reqDbl(),
    egressPermitted: reqBool(),
    executionMode: reqChoice(["VALIDATE_ONLY", "VALIDATE_AND_EXECUTE"]),
    validationDigest: reqStr(),
    governanceStatus: reqChoice(["admitted", "passed", "recorded", "blocked"]),
    createdAt: reqTs(),
  },
});

export const actionRegisterDependentContext = defineCreateObjectAction({
  objectType: objDependentContext,
  apiName: "register-dependent-context",
  displayName: "Register Dependent Context",
  description: "Registers a new dependent type-theoretic context and initiates coherence and target-invariance checks.",
  status: "active",
  parameterConfiguration: {
    contextId: reqStr(),
    contextName: reqStr(),
    isCoherent: reqBool(),
    hasTargetInvariance: reqBool(),
    egressPermitted: reqBool(),
    executionMode: reqChoice(["VALIDATE_ONLY", "VALIDATE_AND_EXECUTE"]),
    validationDigest: reqStr(),
    governanceStatus: reqChoice(["admitted", "passed", "recorded", "blocked"]),
    createdAt: reqTs(),
  },
});

export const actionCheckAxiomConservativity = defineCreateObjectAction({
  objectType: objAxiomDeclaration,
  apiName: "check-axiom-conservativity",
  displayName: "Check Axiom Conservativity",
  description: "Validates that an axiom is scoped conservatively over the reference foundation (HF and Mathlib ZFSet models).",
  status: "active",
  parameterConfiguration: {
    axiomId: reqStr(),
    axiomLabel: reqStr(),
    isFoundation: reqBool(),
    isConservative: reqBool(),
    egressPermitted: reqBool(),
    executionMode: reqChoice(["VALIDATE_ONLY", "VALIDATE_AND_EXECUTE"]),
    validationDigest: reqStr(),
    governanceStatus: reqChoice(["admitted", "passed", "recorded", "blocked"]),
    createdAt: reqTs(),
  },
});

export const actionValidateTranslationHypotheses = defineCreateObjectAction({
  objectType: objTranslationPreservation,
  apiName: "validate-translation-hypotheses",
  displayName: "Validate Translation Hypotheses",
  description: "Checks whether all explicit hypotheses for a translation preservation/reflection are discharged.",
  status: "active",
  parameterConfiguration: {
    translationId: reqStr(),
    sourceStructure: reqStr(),
    targetStructure: reqStr(),
    preservesIncidence: reqBool(),
    egressPermitted: reqBool(),
    executionMode: reqChoice(["VALIDATE_ONLY", "VALIDATE_AND_EXECUTE"]),
    validationDigest: reqStr(),
    governanceStatus: reqChoice(["admitted", "passed", "recorded", "blocked"]),
    createdAt: reqTs(),
  },
});
