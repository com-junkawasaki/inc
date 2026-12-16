<!-- Auto-generated from osdk/ontology.mts + osdk/ontology.oac.kotoba. Do not hand-edit. -->
# com-junkawasaki/inc — Palantir OSDK & Kotoba OaC

- **Ontology RID**: `ri.ontology.main.ontology.com-junkawasaki-inc-v1`
- **Display Name**: Theory of Incidence Ontology
- **Verification State**: `hypothesis`
- **Canonical Interface**: `gov.DomainGovernedArtifact` (zero local interface duplication)
- **Canonical Parent Target**: `oac.SekaiShushuDomain`
- **Cross-Ontology Links (2)**: `incidenceTheoryLeanToRepositoryAnchor` -> `gov.RepositoryAnchor`, `incidenceTheoryLeanToCanonicalParent` -> `oac.SekaiShushuDomain`
- **Indexed Markdown Artifacts**: 27 (`osdk/docs-manifest.oac.kotoba`)

## Local ObjectTypes (6)
- `ResonanceRelation` (PK: `resonanceId`) — A ternary resonance relation instance (i, j, k) where incidences i and j resonate with emergent mode k.
- `LeanProofArtifact` (PK: `artifactId`) — A Lean 4 source file or proof module within the incidence-theory formalization.
- `AxiomDeclaration` (PK: `axiomId`) — An axiom (A1 through A17) declared in the incidence-theory foundation.
- `DependentContext` (PK: `contextId`) — A dependent type-theoretic context used in the scoped syntax and semantic substitution constructions.
- `CompletionClaim` (PK: `claimId`) — A claim that a specific proof obligation or gap has been completed within the formalization.
- `TranslationPreservation` (PK: `translationId`) — A record of a translation between incidence structures that preserves or reflects structure.
