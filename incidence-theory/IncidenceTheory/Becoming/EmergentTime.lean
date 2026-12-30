import IncidenceTheory.Becoming.Persistence

/-! Order information induced by a directed relation. No clock, duration or
    physical interpretation is assumed in the construction of Stage. -/
namespace IncidenceCore.Becoming
universe u
variable {V : Type u} (R : V → V → Prop)

def stageSetoid : Setoid V := ⟨Mutual R, mutual_equivalence R⟩
abbrev Stage := Quotient (stageSetoid R)
def stage (i : V) : Stage R := Quotient.mk _ i

def precedes : Stage R → Stage R → Prop :=
  Quotient.lift₂ (Reach R) (by
    intro i j k l a b
    change Mutual R i k at a
    change Mutual R j l at b
    exact propext ⟨fun p => (a.2.trans p).trans b.1, fun p => (a.1.trans p).trans b.2⟩)

theorem precedes_refl (x : Stage R) : precedes R x x := by
  induction x using Quotient.ind with
  | _ i => exact Reach.refl

theorem precedes_trans (x y z : Stage R) :
    precedes R x y → precedes R y z → precedes R x z := by
  induction x using Quotient.ind with
  | _ i =>
    induction y using Quotient.ind with
    | _ j =>
      induction z using Quotient.ind with
      | _ k => exact fun h g => Reach.trans (R := R) (x := i) (y := j) (z := k) h g

theorem precedes_antisymm (x y : Stage R) :
    precedes R x y → precedes R y x → x = y := by
  induction x using Quotient.ind with
  | _ i =>
    induction y using Quotient.ind with
    | _ j => exact fun h g => Quotient.sound (show Mutual R i j from ⟨h,g⟩)

theorem stage_injective_iff :
    (∀ x y, stage R x = stage R y → x = y) ↔ AntisymmReach R :=
  ⟨fun h i j p => h i j (Quotient.sound p), fun h _ _ p => h (Quotient.exact p)⟩

/-- Every weakly monotone natural-valued clock factors uniquely through stages. -/
theorem clock_factor (clock : V → Nat) (mono : ∀ i j, R i j → clock i ≤ clock j) :
    ∃ c : Stage R → Nat, (∀ i, c (stage R i) = clock i) ∧
      (∀ x y, precedes R x y → c x ≤ c y) ∧
      ∀ d : Stage R → Nat, (∀ i, d (stage R i) = clock i) → d = c := by
  have m : ∀ i j, Reach R i j → clock i ≤ clock j := by
    intro i j p
    induction p with
    | refl => exact Nat.le_refl _
    | step _ e ih => exact Nat.le_trans ih (mono _ _ e)
  refine ⟨Quotient.lift clock (fun i j h => Nat.le_antisymm (m i j h.1) (m j i h.2)),
    fun _ => rfl, ?_, ?_⟩
  · intro x y
    induction x using Quotient.ind with
    | _ i =>
      induction y using Quotient.ind with
      | _ j => exact m i j
  · intro d h
    funext x
    induction x using Quotient.ind with
    | _ i => exact h i

/-- Adjacent-time handoffs cannot themselves produce a nontrivial SCC. -/
theorem dated_no_candidate {t : V → Nat} (d : Dated R t) : ¬ ∃ C, Candidate R C := by
  apply no_candidate_iff.mpr
  intro i j h
  rcases h.1.date d with eq | lt
  · exact eq
  · rcases h.2.date d with eq | gt
    · exact eq.symm
    · omega

theorem duration_not_determined :
    ∃ c d : Nat → Nat, (∀ i j, c i < c j ↔ d i < d j) ∧
      c 0 = d 0 ∧ c 1 - c 0 ≠ d 1 - d 0 :=
  ⟨id, fun n => 2*n, fun i j => by simp, rfl, by decide⟩

end IncidenceCore.Becoming
