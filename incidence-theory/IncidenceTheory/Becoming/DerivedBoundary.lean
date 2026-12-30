import IncidenceTheory.Becoming.Birth

namespace IncidenceCore.Becoming
universe u
variable {V : Type u} {R : V → V → Prop} {C : V → Prop} {x y : V}

def Outgoing (R : V → V → Prop) (C : V → Prop) (i j : V) := R i j ∧ C i ∧ ¬ C j
def Incoming (R : V → V → Prop) (C : V → Prop) (i j : V) := R i j ∧ ¬ C i ∧ C j

theorem candidate_closed (h : Candidate R C) (hx : C x) (m : Mutual R x y) : C y := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact (mutual_equivalence R).trans hx m

/-- A return from an exterior target would make it an interior member. -/
theorem outgoing_no_return (h : Candidate R C) (e : Outgoing R C x y) : ¬ Reach R y x :=
  fun p => e.2.2 (candidate_closed h e.2.1 ⟨.edge e.1, p⟩)

theorem incoming_no_return (h : Candidate R C) (e : Incoming R C x y) : ¬ Reach R y x :=
  fun p => e.2.1 (candidate_closed h e.2.2 ⟨p, .edge e.1⟩)

theorem first_birth_boundary (dag : AntisymmReach R) {a b : V}
    (ne : a ≠ b) (h : Candidate (Insert R a b) C) :
    Outgoing (Insert R a b) C x y ↔ R x y ∧ Corridor R a b x ∧ ¬ Corridor R a b y := by
  obtain ⟨p,rfl⟩ := (first_birth dag ne C).mp h
  constructor
  · rintro ⟨e | ⟨rfl,rfl⟩, hx, hy⟩
    · exact ⟨e,hx,hy⟩
    · exact False.elim (hy ⟨.refl,p⟩)
  · exact fun h => ⟨.inl h.1,h.2⟩

/-- Candidate extraction commutes with the loop-free Inc encoding. -/
theorem Encoding.decode_candidate {U : Type} [DecidableEq U] (adj : U → List U)
    (irr : ∀ i, i ∉ adj i) (D : U → Prop) :
    Candidate (fun i j => ∃ e ∈ (Encoding.graph adj irr).boundary (some i), e.i = some j) D ↔
      Candidate (fun i j => j ∈ adj i) D := by
  have eq : (fun i j => ∃ e ∈ (Encoding.graph adj irr).boundary (some i), e.i = some j) =
      (fun i j => j ∈ adj i) := by
    funext i j
    exact propext (Encoding.decode_graph adj irr i j)
  rw [eq]

end IncidenceCore.Becoming
