import IncidenceTheory.Becoming.Endogenous
import IncidenceTheory.Becoming.EmergentTime
import IncidenceTheory.Becoming.SelfMaintenance
import IncidenceTheory.Becoming.LineageQuotient

namespace IncidenceCore.Becoming.Examples

/-- A concrete Inc (two local labels plus unit) admits both directed flips.
    The only selected modes are the existing unit operations. -/
def flipInc : Incidence (Option Bool) Unit Unit :=
  let base := Encoding.graph (V := Bool) (fun _ => []) (by simp)
  { base with
    resonance := fun x y z => base.glue x y = some z ∨
      (y = some true ∧ ((x = some false ∧ z = some true) ∨
        (x = some true ∧ z = some false)))
    selected_resonates := fun h => Or.inl h }

theorem realized_example :
    ∃ h : History flipInc, ∃ port : (Option Bool × Option Bool × Option Bool) → Bool → Option Bool,
      (¬ ∃ C, Candidate (h.window 0 port).flow C) ∧
      (∃ C, Candidate (h.window 1 port).flow C) :=
  History.change_without_individual_ids flipInc (some false) (some true) (some true)
    (by decide) (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩) (.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩)

/-- 0 → 1 → 2 with a side exit 1 → 3. Other numbers are isolated. -/
def branch (x y : Nat) := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ (y = 2 ∨ y = 3))

theorem forward {i j} (p : Reach branch i j) : i ≤ j := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ e ih => unfold branch at e; omega

theorem before : AntisymmReach branch :=
  fun _ _ h => Nat.le_antisymm (forward h.1) (forward h.2)

theorem close_loop (C : Nat → Prop) :
    Candidate (Insert branch 2 0) C ↔ C = (fun i => i ≤ 2) := by
  have p : Reach branch 0 1 := .edge (.inl ⟨rfl,rfl⟩)
  have q : Reach branch 1 2 := .edge (.inr ⟨rfl,.inl rfl⟩)
  have shape : Corridor branch 2 0 = (fun i => i ≤ 2) := by
    funext i
    apply propext
    refine ⟨fun h => forward h.2, fun hi => ?_⟩
    change i ≤ 2 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨.refl,p.trans q⟩
    · exact ⟨p,q⟩
    · exact ⟨p.trans q,.refl⟩
  rw [first_birth before (by decide : 2 ≠ 0),shape]
  exact ⟨And.right, fun eq => ⟨p.trans q,eq⟩⟩

theorem side_exit : Outgoing (Insert branch 2 0) (fun i => i ≤ 2) 1 3 :=
  ⟨.inl (.inr ⟨rfl,.inr rfl⟩),by decide,by decide⟩

theorem no_return_no_birth : ¬ ∃ C, Candidate (Insert branch 2 3) C := by
  intro h
  have le := forward ((first_birth_iff before (by decide : 2 ≠ 3)).mp h)
  omega

end IncidenceCore.Becoming.Examples

namespace IncidenceCore.Becoming.Examples
open Response

def initialFlip (x y : Option Bool) := x = some false ∧ y = some true

theorem initialFlip_allowed : ∀ x y, initialFlip x y → allowed flipInc (some true) x y :=
  fun _ _ e => .inr ⟨rfl,.inl e⟩

theorem initialFlip_dag : AntisymmReach initialFlip := by
  have shape : ∀ {x y}, Reach initialFlip x y → x = y ∨ initialFlip x y := by
    intro x y path
    induction path with
    | refl => exact .inl rfl
    | step _ edge ih =>
      rcases ih with rfl | old
      · exact .inr edge
      · exact .inr ⟨old.1,edge.2⟩
  intro x y m
  rcases shape m.1 with e | f
  · exact e
  rcases shape m.2 with e | g
  · exact e.symm
  · cases f.1.symm.trans g.2

/-- One realized direction at time zero, with no timed external input. -/
theorem generated_flip (b : Nat) :
    let h := history flipInc (some true) initialFlip b initialFlip_allowed
    (¬ ∃ C, Candidate (h.window 0 ports).flow C) ∧
      ∀ n : Nat, (∃ C, Candidate (h.window (n+1) ports).flow C) ↔ 0 < b := by
  refine ⟨initial_absent _ _ _ _ _ initialFlip_dag, fun n => ?_⟩
  rw [window_birth_iff _ _ _ _ _ initialFlip_dag]
  exact ⟨And.left,fun pos => ⟨pos,some false,some true,by decide,⟨rfl,rfl⟩,
    .inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩⟩

end IncidenceCore.Becoming.Examples
