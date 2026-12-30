# Theory of Incidence

`inc` is a Lean 4 formalization of incidence structures, bisimulation,
translations, internal logic, dependent raw syntax, and selected mathematical
constructions.

Its central interaction primitive is the ternary relation
`resonance i j k`: incidences `i` and `j` resonate with emergent mode `k`.
Resonance may be multi-valued. `selectedMode i j` is only a computable choice
of one mode and preserves compatibility with the historical `glue` API.

The root README is intentionally a short dashboard. Detailed proof history is
kept under [`docs/`](docs/).

## Current status

| Area | Status |
|---|---|
| Incidence core and bisimulation | Checked |
| Ternary resonance primitive | Checked; symmetric physical law is `ResonanceSpec` |
| Concrete consistency models | Checked |
| Translation preservation/reflection | Checked under explicit hypotheses |
| Propositional internal logic | Soundness and completeness checked |
| Reference foundation | HF and Mathlib ZFSet actual-infinity models, scoped conservativity, and constant-free first-order Kripke completeness checked |
| Dependent raw calculus | Pi, Sigma, Identity, reduction and semantics checked |
| Structural rename/substitution preservation | Complete; certificate inhabited |
| Quotient theory | Conditional general theory plus concrete simplex quotient |
| Existing mathematics | Peano, integers, faithful ordered rational field, Dedekind-complete additive real resonance, HF sets, pairs, trees, paths, simplices, product, sum, quotient |
| Unit-fiber relational semantics | Legacy alignment-dependent API being replaced |
| Integer/rational/analysis reconstruction | Dedekind-complete relational ordered field with complete absolute-value metric and sequence-limit theory checked; continuity and broader analysis remain open |

The structural preservation completion certificate is
`incDepRawNormalizedBasicPreservation : IncDepRawNormalizedBasicPreservation`.
It packages total formation/typing renaming, total substitution with proved
lift, and an unconditional closed identity instance.

The scoped foundational capstone is
`ReferenceFoundation.completeFoundationCertificate`. It combines the finite
conservative Inc interpretation and incidence witness, the actual-infinity
ZFSet model, and varying-domain Kripke completeness for constant-free contexts
and conclusions. It does not claim full ZF, completeness for formulas containing
object constants, or the consistency of Lean itself.

For the generic sum constructor, the obstruction to relational associativity
is now a checked general necessity theorem rather than only a finite
counterexample: associativity of any nonempty sum forces the left factor's
resonance to be unit-reflecting. The converse is now checked under the weaker
local `UnitOutputExactResonanceSpec` law, which only prevents a unit input and
a non-unit input from producing the unit. It permits other extra unit-input
modes; `extraUnitModeNatSumAssociativeSpec` is a checked genuinely multi-valued
witness. `incidenceSum_associative_iff` now gives a complete characterization:
sum associativity is equivalent to associativity of both factors together with
left unit-reflection and exact unit-output. Both local laws are independently
derived from sum associativity. The result is integrated into the conditional
`IncDepRawNormalizedResonanceCompletion.sum` constructor, instantiated by
`natIncidence ⊕ cycleIncidenceFixed`. Quotient descent additionally forces
right-factor bisimulation faithfulness and separation of the left unit class;
it also forbids cross-tag bisimulation. `SumQuotientControlSpec` packages the
exact representative-control data. `SumLeftTypeReflecting` identifies exactly
when the sum's erased type map still permits left-side bisimulation projection.
Under this condition quotient descent is equivalent to the control certificate;
the condition is automatic for the repository's `GraphType` incidences. The
faithful/leafless construction is also proved for arbitrary type carriers under
left and right type reflection, with the original `GraphType` theorem retained
as a derived convenience result. `SumQuotient.lean` upgrades the control laws
to a universal statement: they are equivalent to invariance, hence unique
factorization through the bisimulation quotient, of the canonical observable
`(left ≈-class, left-unit bit) ⊕ exact-right-representative`. The same
classifier is equipped with its generated ternary resonance in
`IncidenceResearch.lean`; its factorization is proved unique among
resonance-preserving morphisms, so the result holds in the category of ternary
resonance systems rather than only in `Type`. Restricting the classifier to its
reachable image strengthens this further: under control its kernel is exactly
bisimilarity, and the induced quotient map is a ternary-resonance-system
isomorphism with exact resonance preservation and reflection.
Controlled sums and their resonance/bisimulation-preserving maps are bundled
as a category in `SumQuotientNaturality.lean`. Quotient and reachable-image
assignments are functors, and the comparison isomorphisms form a checked
natural isomorphism; identity, composition, and representative formulas are
proved explicitly.

See [authoritative status](docs/status.md) for scope, evidence, and remaining
work.

## Incidence/resonance quotient paper

The current mathematical preprint is
**“Exact Descent of Ternary Relations along Incidence Bisimulation
Quotients.”** Its main checked results are:

- exact quotient descent iff incidence bisimulation is a congruence for the
  independent ternary resonance relation;
- uniqueness, universal factorization, kernel-pair coequalizer, congruence
  reflection, and quotient adjunction;
- a finite coordinatewise `3 n^4` obstruction criterion;
- a card-independent structural classification of the 32 support-minimal
  obstruction orbits of the seven-cell simplex selector;
- graded simplicial-family and structural reversible-reaction examples.

The generated [preprint PDF](arxiv/main.pdf), source bundle, 106-row
[Lean-to-paper theorem index](docs/papers/incidence-theorem-index.md), scoped
[prior-art audit](docs/papers/mechanized-prior-art-audit.md), and
[journal gate](docs/papers/journal-submission-gate.tsv) are checked by
`verify.sh`. The arXiv first preprint is internally ready. Journal submission is
still externally gated on subscription-database citation traversal, a
coalgebra/incidence specialist novelty review, and confirmation of author
submission metadata. The project makes no “fourth foundation,” full-ZF/HoTT,
or priority claim for this paper.

## Documentation

- [Relational individuation, histories and limits](docs/relational-individuation.md)
- [Current authoritative status](docs/status.md)
- [Proof map](docs/proofs/README.md)
- [Verification guide](docs/verification.md)
- [Proof-completion audit](docs/inc-proof-completion-audit.md)
- [Gap to a complete foundational proof](docs/adr/2607141850-complete-proof-gap.md)
- [Incidence Theory paper program and remaining gates](docs/adr/260714-incidence-theory-paper-program.md)
- [Exact-descent paper outline](docs/papers/incidence-quotient-outline.md)
- [Cycle-41 maturity ADR](docs/adr/2607100600-inc-theory-maturity-cycle41.md)
- [Detailed checked history](docs/history/post-cycle-41.md)
- [Research log](RESEARCH_LOG.md)

## Lean modules

| Module | Subject |
|---|---|
| `IncidenceTheory.lean` | Core incidence structure and bisimulation |
| `Coherent.lean` | Coherent incidence laws |
| `GraphModel.lean` | Concrete graph/finite models |
| `Logic.lean` | Internal propositional logic |
| `Peano.lean`, `HFSets.lean` | Natural numbers and hereditary finite sets |
| `Pairs.lean`, `Tree.lean` | Ordered pairs and trees |
| `PathComplex.lean`, `Simplex.lean` | Paths and simplicial examples |
| `Product.lean`, `Sum.lean`, `Quotient.lean` | Generic constructors |
| `CrossInstance.lean` | Translations, dependent calculus, semantic preservation |

## Verify

From the repository root:

```bash
./verify.sh
```

The verifier builds the Lean project, runs the examples, and rejects unproved
declarations. A successful run currently builds 56 jobs.

## Scope

The checked core does not assert unconditional pushout preservation,
boundary-square-zero, or completeness for arbitrary translations. Such results
require the hypotheses stated by their Lean declarations.

Likewise, structural substitution preservation is complete at the normalized
readiness level, while the older Unit-fiber relational completion and broader
reconstruction of existing mathematics remain separate follow-up work.
