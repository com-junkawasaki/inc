import IncidenceTheory.Becoming.Endogenous

/-! A source rule is necessary to escape an empty record set. Here the
    selected left-unit mode fires whenever a round is funded. -/
namespace IncidenceCore.Becoming.Response
universe u
variable {I Role T : Type u} [DecidableEq I] (inc : Incidence I Role T) (c : I)

def source (x y : I) := x = inc.unit ∧ y = c

theorem source_allowed : ∀ x y, source inc c x y → allowed inc c x y := by
  rintro x y ⟨rfl,rfl⟩
  exact inc.selected_resonates (inc.unit_left _)

theorem source_dag : AntisymmReach (source inc c) := by
  have shape : ∀ {x y}, Reach (source inc c) x y → x = y ∨ source inc c x y := by
    intro x y p
    induction p with
    | refl => exact .inl rfl
    | step _ e ih =>
      rcases ih with rfl | f
      · exact .inr e
      · exact .inr ⟨f.1,e.2⟩
  intro x y m
  rcases shape m.1 with e | e
  · exact e
  rcases shape m.2 with f | f
  · exact f.symm
  · exact e.1.trans f.1.symm

/-- Closed form. The recurrence below verifies the same update at every
    tick, including the first. The initial graph has no realized records. -/
def ignite : Nat → Nat → I → I → Prop
  | 0, _ => fun _ _ => False
  | _+1, 0 => fun _ _ => False
  | b+1, n+1 => run (allowed inc c) (source inc c) b n

theorem ignition_step (b n : Nat) (x y : I) :
    ignite inc c b (n+1) x y ↔
      pulse (allowed inc c) (ignite inc c b n) (b-n) x y ∨
        (0 < b-n ∧ source inc c x y) := by
  cases b with
  | zero => simp [ignite,pulse]
  | succ b =>
    cases n with
    | zero => simp [ignite,run,pulse]
    | succ n =>
      simp only [ignite,run,Nat.succ_sub_succ_eq_sub]
      refine ⟨Or.inl,?_⟩
      rintro (h | ⟨pos,e⟩)
      · exact h
      · left
        induction n with
        | zero => exact e
        | succ n ih => exact Or.inl (ih (by omega))

def sparked (b : Nat) : History inc where
  occurs n x j y := j = c ∧ ignite inc c b n x y
  admitted := by
    rintro n x j y ⟨rfl,h⟩
    cases b with
    | zero => exact False.elim h
    | succ b =>
      cases n with
      | zero => exact False.elim h
      | succ n => exact run_allowed (source_allowed inc _) b n x y h

theorem sparked_birth_iff (b n : Nat) :
    (∃ C, Candidate ((sparked inc c b).window n ports).flow C) ↔
      2 ≤ n ∧ 2 ≤ b ∧ inc.unit ≠ c ∧ inc.resonance c c inc.unit := by
  cases b with
  | zero =>
    have no := History.empty_window (sparked inc c 0) n ports (fun _ _ _ h => h.2)
    exact iff_of_false no (fun h => by omega)
  | succ b =>
    cases n with
    | zero =>
      have no := History.empty_window (sparked inc c (b+1)) 0 ports (fun _ _ _ h => h.2)
      exact iff_of_false no (fun h => by omega)
    | succ n =>
      change (∃ C, Candidate
        ((history inc c (source inc c) b (source_allowed inc c)).window n ports).flow C) ↔ _
      cases n with
      | zero =>
        exact iff_of_false (initial_absent _ _ _ _ _ (source_dag inc c)) (fun h => by omega)
      | succ n =>
        rw [window_birth_iff _ _ _ _ _ (source_dag inc c)]
        constructor
        · rintro ⟨pos,x,y,ne,⟨rfl,rfl⟩,rev⟩
          exact ⟨by omega,by omega,ne,rev⟩
        · rintro ⟨_,funded,ne,rev⟩
          exact ⟨by omega,_,_,ne,⟨rfl,rfl⟩,rev⟩

end IncidenceCore.Becoming.Response

namespace IncidenceCore.Becoming.Examples
open Response

/-- The same selected glue, with or without a permitted return mode. -/
def sourceInc (enable : Bool) : Incidence (Option Unit) Unit Unit :=
  let base := Encoding.graph (V := Unit) (fun _ => []) (by simp)
  { base with
    resonance := fun x y z => base.glue x y = some z ∨
      (enable = true ∧ x = some () ∧ y = some () ∧ z = none)
    selected_resonates := fun h => Or.inl h }

theorem source_example (enable : Bool) (b n : Nat) :
    (∃ C, Candidate ((sparked (sourceInc enable) (some ()) b).window n ports).flow C) ↔
      2 ≤ n ∧ 2 ≤ b ∧ enable = true := by
  rw [sparked_birth_iff]
  simp [sourceInc,Encoding.graph]

end IncidenceCore.Becoming.Examples
