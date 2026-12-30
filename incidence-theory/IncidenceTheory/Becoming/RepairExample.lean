import IncidenceTheory.Becoming.Examples
import IncidenceTheory.Becoming.Intervention

namespace IncidenceCore.Becoming.Examples
open Response

abbrev a := some false
abbrev z := some true
abbrev permitted := allowed flipInc z
abbrev pair := pulse permitted initialFlip 1

/-- Delete the generated direction every round. -/
def strike (_ : Nat) (S : Net (Option Bool)) := Drop S z a

/-- Toy conversion law, with no scheduled supply. -/
noncomputable def harvest (S : Net (Option Bool)) : Nat := by
  classical
  exact if S a z then 1 else 0

theorem pair_back : pair z a :=
  .inr ⟨by decide,⟨rfl,rfl⟩,.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem pair_ok : ∀ x y, pair x y → permitted x y :=
  fun x y e => e.elim (initialFlip_allowed x y) (fun p => p.2.2)

theorem survivor (k : Nat) : strike k pair = initialFlip := by
  funext x y
  apply propext
  constructor
  · rintro ⟨h | ⟨_,rev,_⟩,cut⟩
    · exact h
    · exact False.elim (cut ⟨rev.2,rev.1⟩)
  · rintro ⟨rfl,rfl⟩
    exact ⟨.inl ⟨rfl,rfl⟩,by decide⟩

theorem repairable_strike (k : Nat) : Repairable pair (strike k pair) := by
  rw [survivor]
  intro x y e miss
  exact (e.resolve_left miss).2.1

theorem strike_limit (b n : Nat) :
    Maintained permitted pair strike (fun _ => 0) b n ↔ n ≤ b := by
  apply finite_reserve_iff (generated_closed _ _ (by decide : 0 < 1)) pair_ok
    (fun _ _ _ h => h.1) _ repairable_strike
  intro k eq
  have h : strike k pair z a := eq.symm ▸ pair_back
  exact h.2 ⟨rfl,rfl⟩

theorem harvest_sustains (n : Nat) : (cycle permitted pair strike harvest 1 n).1 = pair := by
  have gain : ∀ k, 0 < harvest (strike k pair) := by
    intro k
    rw [survivor]
    simp [harvest,initialFlip,a,z]
  exact renewable (generated_closed _ _ (by decide : 0 < 1)) pair_ok
    (fun _ _ _ h => h.1) repairable_strike (by decide : 0 < 1) gain n n (Nat.le_refl n)

/-- All unperturbed windows match, but a single blocked input removes
    every nontrivial component of the replay at the next observation. -/
theorem flip_intervention (k : Nat) :
    let u := replay permitted pair strike harvest 1
    (∀ n, external pair strike u n = (cycle permitted pair strike harvest 1 n).1) ∧
    (∃ C, Candidate (cycle permitted pair strike harvest 1 (k+1)).1 C) ∧
    (¬ ∃ C, Candidate (external pair strike (clamp u k) (k+1)) C) := by
  refine ⟨replay_exact _ _ _ _ _,?_,?_⟩
  · rw [harvest_sustains]
    exact exists_candidate_iff.mpr
      ⟨z,a,by decide,.edge pair_back,.edge (.inl ⟨rfl,rfl⟩)⟩
  · rw [clamped_step,harvest_sustains,survivor]
    exact no_candidate_iff.mpr initialFlip_dag

end IncidenceCore.Becoming.Examples
