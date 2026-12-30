# Relational individuation in Inc

The input is a family of **realized records** with local port matches.
A candidate is an output of a stated observation policy. The input contains
no identifier for a persisting individual. It still has records, labels,
a choice of roles, and a mathematical carrier.

All declarations below are in `IncidenceCore.Becoming`, under
[IncidenceTheory/Becoming](../incidence-theory/IncidenceTheory/Becoming).
The core Inc axioms are unchanged.

## P0 — one window and one handoff

1. `History` requires that each occurrence be admissible.
   `history_not_determined` constructs two different admissible histories
   of every Inc. In particular, choosing a resonance mode supplies no date.
2. `Presentation.Position` identifies joined ends of directed records.
   `position_universal` gives unique factorization for any assignment
   respecting those joins. The labels used by `History.window` specify a
   local projection of a triple. The projection may forget information.
   `Encoding.decode_graph` and `Encoding.decode_candidate` give a separate
   exact embedding of loop-free adjacency lists into Inc boundaries.
3. `decomposition_iff` characterizes the unique partition whose blocks are
   internally mutually reachable and whose contraction has no cycles
   between distinct blocks. A `Candidate` is a non-singleton class.
   `mutual_rename` proves invariance under relabeling with an edge-preserving
   inverse. This is the classical strong-component criterion, chosen as
   one explicit policy. It excludes singleton loops and overlapping blocks.
4. `mutual_insert_iff` gives the exact update even for cyclic inputs.
   If reachability is antisymmetric, inserting a → b with a ≠ b creates
   a candidate iff b already reaches a. By `first_birth` its members are
   exactly the positions reachable from b that can reach a. The positions
   are fixed during insertion. `first_birth_boundary` computes outgoing
   links of that class. This cut differs from an Inc endpoint list.
5. `History.change_without_individual_ids` uses two admissible reversed
   records to realize an empty window and then a non-empty candidate
   space in one history. `Examples.realized_example` instantiates all
   hypotheses with a concrete Inc. `Examples.close_loop` checks
   0 → 1 → 2 with 1 → 3. Adding 2 → 0 yields exactly {0,1,2} with an exit
   to 3. Adding 2 → 3 instead yields no candidate.
6. `inherits_least` and `inherits_covers` characterize the least relation
   on blocks covering witnessed transfers between their members. No
   transfer evidence can mean missing data. Absence of evidence alone
   cannot establish death or first appearance.

## P1 — continuity and loss of evidence

For an edge relation advancing exactly one discrete tick per edge,
`chainPartition_iff` gives a necessary and sufficient condition for a
partition retaining every edge and making any two members of one block
comparable by reachability. Each vertex has at most one predecessor and
at most one successor. `chainPartition_unique` identifies the partition.
The proof works without a finite horizon. Forks and merges have concrete
counterexamples in Branching.lean.

`lineage_descent_iff` and `lineage_unique` characterize **exact** binary
descent with two potentially different setoids. `bisim_loses_lineage`
uses two distinct labels in an actual Inc encoding: empty boundaries make
them bisimilar, but only one has a specified transfer. Keep the transfer
on the original occurrences unless the two-coordinate test passes.

## P2 — resilience and order

- `failure_preserves_iff` tests a single deletion. `recovery_iff` permits
  a different edge set on the same positions and requires both restored
  internal reach and exclusion of mutually reachable outsiders.
- `repair_requires_new_route` shows that regaining a lost internal path
  requires at least one link unsupported by the preceding reach relation
  during the interval. `passive_trace_ambiguous` gives two Boolean update
  laws agreeing when input equals state and disagreeing under intervention.
  These results do not identify an autonomous repair mechanism.
- `Stage` quotients mutual reach. Directed reach induces a partial order
  there and every monotone natural-valued clock factors uniquely through
  it. `duration_not_determined` separates ordering from metric duration.
  `dated_no_candidate` explains why strictly advancing handoffs cannot
  double as the within-window interaction relation.

Open work includes endogenous firing rules, causal intervention criteria,
overlapping and nested individuals, and recovering elapsed physical time
with additional empirical structure. The formal results do not entail
that a block is alive, conscious or metaphysically independent.

## Reproduction

Use the repository toolchain. From `incidence-theory/`:

```sh
lake build IncidenceTheory.Becoming.Examples
lake build
lake env lean CompletionAudit.lean
```

The repository verifier runs the integrated checks, including the dependency
allowlist for the new declarations, via `./verify.sh` from the repository root.
