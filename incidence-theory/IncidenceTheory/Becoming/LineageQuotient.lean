import IncidenceTheory.Becoming.Branching

/-! Binary, heterogeneous analogue of exact resonance descent. -/
namespace IncidenceCore.Becoming
universe u v
variable {V : Type u} {W : Type v}

def Compatible (s : Setoid V) (t : Setoid W) (L : V → W → Prop) :=
  ∀ i i' j j', s.r i i' → t.r j j' → (L i j ↔ L i' j')

def Exact (s : Setoid V) (t : Setoid W) (L : V → W → Prop)
    (F : Quotient s → Quotient t → Prop) :=
  ∀ i j, F (Quotient.mk s i) (Quotient.mk t j) ↔ L i j

theorem lineage_descent_iff (s : Setoid V) (t : Setoid W) (L : V → W → Prop) :
    (∃ F, Exact s t L F) ↔ Compatible s t L := by
  constructor
  · rintro ⟨F,h⟩ i i' j j' a b
    rw [← h i j, ← h i' j', Quotient.sound a, Quotient.sound b]
  · intro h
    exact ⟨Quotient.lift₂ L (fun i j i' j' a b => propext (h i i' j j' a b)),
      fun _ _ => Iff.rfl⟩

theorem lineage_unique {s : Setoid V} {t : Setoid W} {L : V → W → Prop}
    {F G : Quotient s → Quotient t → Prop}
    (a : Exact s t L F) (b : Exact s t L G) : F = G := by
  funext i j
  induction i using Quotient.ind with
  | _ x =>
    induction j using Quotient.ind with
    | _ y => exact propext ((a x y).trans (b x y).symm)

/-- Distinct source observations have identical empty boundaries and equal type.
    A handoff distinguishing them cannot be recovered from Inc bisimulation. -/
theorem bisim_loses_lineage :
    let inc := Encoding.graph (V := Bool) (fun _ => []) (by simp)
    let s := approxBisimSetoid inc
    ¬ ∃ F, Exact s s (fun x _ => x = some true) F := by
  intro inc s ex
  have indist : s.r (some true) (some false) := by
    exact ⟨approxEq inc, isBisimulation_approxEq inc, rfl, rfl⟩
  have h := (lineage_descent_iff s s _).mp ex
  have bad : (some true : Option Bool) = some false :=
    ((h _ _ none none indist (s.iseqv.refl _)).mp rfl).symm
  cases bad

end IncidenceCore.Becoming
