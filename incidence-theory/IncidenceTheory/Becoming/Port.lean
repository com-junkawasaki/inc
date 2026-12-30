import IncidenceTheory.Becoming.Occurrence

namespace IncidenceCore.Becoming
universe u v

/-- No carrier of persisting individuals: each record has two local ports. -/
structure Presentation where
  Record : Type u
  join : (Record × Bool) → (Record × Bool) → Prop

namespace Presentation
variable (p : Presentation)
abbrev Position := Quot p.join
def place : p.Record × Bool → p.Position := Quot.mk p.join

theorem position_universal {X : Type v} (f : p.Record × Bool → X)
    (agree : ∀ a b, p.join a b → f a = f b) :
    ∃ g : p.Position → X, (∀ a, g (p.place a) = f a) ∧
      ∀ h : p.Position → X, (∀ a, h (p.place a) = f a) → h = g := by
  refine ⟨Quot.lift f agree, fun _ => rfl, fun h hh => ?_⟩
  funext q
  induction q using Quot.ind with
  | _ a => exact hh a

def flow (x y : p.Position) : Prop :=
  x ≠ y ∧ ∃ e : p.Record, p.place (e, false) = x ∧ p.place (e, true) = y

end Presentation

/- Encode loop-free adjacency lists in Inc. The added unit has no outgoing references. -/
namespace Encoding
variable {V : Type} [DecidableEq V]

def endpoint (x : V) : Endpoint (Option V) Unit := ⟨some x, (), .pos, 1, by decide⟩

def graph (adj : V → List V) (irreflexive : ∀ x, x ∉ adj x) :
    Incidence (Option V) Unit Unit where
  boundary
    | none => []
    | some x => (adj x).map endpoint
  typeFunc _ := ()
  glue
    | none, y => some y
    | x, none => some x
    | some _, some _ => none
  unit := none
  guards := ⟨fun _ _ => true⟩
  type_consistent _ _ _ := rfl
  sign_rules _ e _ := by cases e.sign <;> simp
  multiplicities _ e _ := e.mult_pos
  well_founded := by
    rintro (_ | x) ⟨e, mem, he⟩
    · exact List.not_mem_nil mem
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
      have : y = x := Option.some.inj he
      exact irreflexive x (this ▸ hy)
  unit_left x := by cases x <;> rfl
  unit_right x := by cases x <;> rfl
  type_preserve := by intros; rfl

theorem decode_graph (adj : V → List V) (h : ∀ x, x ∉ adj x) (x y : V) :
    (∃ e ∈ (graph adj h).boundary (some x), e.i = some y) ↔ y ∈ adj x := by
  constructor
  · rintro ⟨e, mem, he⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
    have : z = y := Option.some.inj he
    exact this ▸ hz
  · exact fun hy => ⟨endpoint y, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩

end Encoding
end IncidenceCore.Becoming
