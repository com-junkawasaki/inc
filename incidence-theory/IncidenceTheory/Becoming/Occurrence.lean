import IncidenceTheory

/-! An admitted ternary mode need never occur. Time and observation are additional data. -/
namespace IncidenceCore.Becoming
universe u
variable {I R T : Type u} [DecidableEq I]

structure History (inc : Incidence I R T) where
  occurs : Nat → I → I → I → Prop
  admitted : ∀ {t i j k}, occurs t i j k → inc.resonance i j k

theorem histories_differ (inc : Incidence I R T) {i j k : I} (h : inc.resonance i j k) :
    ∃ a b : History inc, (∀ t x y z, ¬ a.occurs t x y z) ∧
      (∀ t x y z, b.occurs t x y z ↔ t = 0 ∧ x = i ∧ y = j ∧ z = k) := by
  refine ⟨⟨fun _ _ _ _ => False, fun h => False.elim h⟩,
    ⟨fun t x y z => t = 0 ∧ x = i ∧ y = j ∧ z = k, ?_⟩, ?_, ?_⟩
  · rintro t x y z ⟨_, rfl, rfl, rfl⟩
    exact h
  · exact fun _ _ _ _ h => h
  · exact fun _ _ _ _ => Iff.rfl

theorem history_not_determined (inc : Incidence I R T) :
    ∃ a b : History inc, a.occurs ≠ b.occurs := by
  obtain ⟨a, b, ha, hb⟩ := histories_differ inc (inc.selected_resonates (inc.unit_left inc.unit))
  refine ⟨a, b, fun eq => ?_⟩
  have yes := (hb 0 inc.unit inc.unit inc.unit).mpr ⟨rfl, rfl, rfl, rfl⟩
  rw [← eq] at yes
  exact ha _ _ _ _ yes

end IncidenceCore.Becoming
