import IncidenceTheory.Becoming.DerivedBoundary

/-! Transport evidence between windows with possibly different position types. -/
namespace IncidenceCore.Becoming
universe u v
variable {V : Type u} {W : Type v}

/-- A block is supplied only with evidence for its membership rule. -/
abbrev Block (R : V → V → Prop) := {C : V → Prop // Candidate R C}

variable {R : V → V → Prop} {S : W → W → Prop}

def Inherits (handoff : V → W → Prop) (C : Block R) (D : Block S) : Prop :=
  ∃ x y, C.val x ∧ D.val y ∧ handoff x y

def Covers (handoff : V → W → Prop) (L : Block R → Block S → Prop) : Prop :=
  ∀ C D x y, C.val x → D.val y → handoff x y → L C D

theorem inherits_least (handoff : V → W → Prop) (L : Block R → Block S → Prop) :
    Covers handoff L ↔ ∀ C D, Inherits handoff C D → L C D := by
  constructor
  · rintro h C D ⟨x,y,hx,hy,e⟩
    exact h C D x y hx hy e
  · exact fun h C D x y hx hy e => h C D ⟨x,y,hx,hy,e⟩

theorem inherits_covers (handoff : V → W → Prop) :
    Covers (R := R) (S := S) handoff (Inherits handoff) :=
  (inherits_least _ _).mpr fun _ _ h => h

theorem inherits_monotone {f g : V → W → Prop} (h : ∀ i j, f i j → g i j)
    (C : Block R) (D : Block S) : Inherits f C D → Inherits g C D := by
  rintro ⟨x,y,hx,hy,e⟩
  exact ⟨x,y,hx,hy,h x y e⟩

/- A history can supply directed records using a chosen projection of
    ternary occurrences. This policy never infers occurrence from admissibility. -/
namespace History
variable {I Role T : Type u} [DecidableEq I] {inc : Incidence I Role T}
variable (h : History inc) (t : Nat)

abbrev RecordAt := {r : I × I × I // h.occurs t r.1 r.2.1 r.2.2}

/-- The caller chooses how to interpret ports; no built-in personal identifiers. -/
def window (port : (I × I × I) → Bool → V) : Presentation where
  Record := h.RecordAt t
  join a b := port a.1.val a.2 = port b.1.val b.2

theorem empty_window (port : (I × I × I) → Bool → V)
    (absent : ∀ i j k, ¬ h.occurs t i j k) :
    ¬ ∃ C, Candidate (h.window t port).flow C := by
  rintro ⟨_, x, _⟩
  induction x using Quot.ind with
  | _ p => exact absent _ _ _ p.1.property

end History
end IncidenceCore.Becoming
