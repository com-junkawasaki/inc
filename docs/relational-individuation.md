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

## P2 — when does an admissible mode fire?

The following results use the additional laws in namespace `Response`.
Write A(x,y) for the Inc condition `resonance x c y` at a fixed middle
label c. One funded round retains the current relation R and adds all
permitted replies to existing links. One unit pays for a whole synchronous
round, including idle rounds. A newly added link can trigger a reply only
on the next round. The cost model does not count links.

| Initial records | Rule | First non-singleton candidate in the realized port quotient |
| --- | --- | --- |
| Acyclic seed | Retain and reply | At tick 1 iff the budget is positive and some x → y with x ≠ y admits y → x. |
| Empty | Every event requires a prior event | Never, even with a time-dependent rule. |
| Empty | Also fire the allowed left-unit mode in every funded round | At tick 2 iff at least two rounds are funded, c differs from the unit, and A(c,unit) holds. |

`window_birth_iff` in Endogenous.lean and `sparked_birth_iff` in
Ignition.lean cover every observation time. `saturated` explains the
one-step bound for reply alone. `no_seed` gives the general obstruction.
The unit law implies permission. The decision to realize the unit mode
is an explicit source rule (`ignition_step`). In `source_example` the
same glue gives different outcomes when the return mode is toggled.
An empty record set still presupposes the Inc structure and dynamics.

## P2 — damage, renewal and a controlled comparison

1. **Repair.** Suppose R is allowed and closed under permitted replies.
   For survivors S contained in R, `restore_iff` gives exact recovery
   iff S already equals R or the round is funded and the reverse of every
   missing edge survives. Losing both directions is permanent under
   reply alone (`pair_extinct`). Restoring an entire relation is stronger
   than recovering its blocks. `block_repair_iff` treats a single deletion
   that actually destroyed an internal route.
2. **Maintenance.** At each round, remove links, respond using the
   current balance, debit one unit down to a floor of zero, then credit
   income computed from survivors. Income is available next round.
   `maintained_iff` tests every prefix against the balance along the
   fully restored trace. With real, repairable damage each round and no
   income, n rounds succeed iff n does not exceed the initial balance
   (`finite_reserve_iff`). Positive initial funding and income of at least
   one each round suffice indefinitely for repairable damage.
   `generated_maintained` connects birth to this result using a separate
   maintenance reserve. The target block never enters the update.
3. **Intervention.** An external model carries surviving links and adds
   a prerecorded supply. `replay_exact` matches every observed relation.
   `replay_necessary` says every matching input must contain the replay
   links. `distinguish_iff` separates the two models immediately after
   a one-round cutoff iff that round would add a new link. A block-level
   test can use loss of an internal path (`distinguish_block`).
4. **Witness.** In RepairExample.lean the generated reverse direction
   fails every round. The surviving forward link yields one credit.
   `strike_limit`, `harvest_sustains` and `flip_intervention` compare
   depletion, renewal and external replay in the same Inc example.
   The internal block is present after each update. It can disappear
   between damage and repair.

## P2 — turnover and elapsed counts

- **Turnover.** For handoffs between different carriers, assume at least
  two distinct recipients. `unique_successor_iff` characterizes one
  inherited block containing all of them by pairwise mutual reach.
  `exact_turnover_iff` additionally excludes outsiders when membership
  must equal the recipient set. `split_successors` shows that even a
  total handoff alone permits a split.
- **Calibration.** Supply nonnegative integer edge lengths and a root
  reaching every position. `calibrated_iff` gives a unique additive
  clock with zero at the root iff all paths from the root to each
  destination have equal totals. The clock descends to stages and
  every edge on a cycle has length zero. `inconsistent_shortcut` shows
  why acyclicity alone fails.

These are conditional models. Open questions include the origin of the
firing rule, a resource production law justified independently of the
example, identification among unknown mechanisms, endogenous handoffs
during turnover, overlapping or nested blocks and empirical clock units.
The results do not establish that a block is alive or conscious.

## Reproduction

Use the repository toolchain. From `incidence-theory/`:

```sh
lake build IncidenceTheory.Becoming.RepairExample IncidenceTheory.Becoming.Ignition \
  IncidenceTheory.Becoming.Turnover IncidenceTheory.Becoming.Calibration
lake build
lake env lean CompletionAudit.lean
```

The repository verifier runs the integrated checks, including the dependency
allowlist for the new declarations, via `./verify.sh` from the repository root.
