import IncidenceTheory.Becoming.Inheritance
import IncidenceTheory.Becoming.SelfMaintenance

/-! No common carrier or bijection is required. A handoff image can
    contain multiple recipients for one source, or lose some sources. -/
namespace IncidenceCore.Becoming
universe u v
variable {V : Type u} {W : Type v} {R : V → V → Prop} {S : W → W → Prop}
  (H : V → W → Prop) (C : Block R)

def recipients (y : W) := ∃ x, C.val x ∧ H x y

theorem inherits_recipient (D : Block S) :
    Inherits H C D ↔ ∃ y, recipients H C y ∧ D.val y := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    exact ⟨y,⟨x,hx,e⟩,hy⟩
  · rintro ⟨y,⟨x,hx,e⟩,hy⟩
    exact ⟨x,y,hx,hy,e⟩

theorem block_at (D : Block S) {y : W} (hy : D.val y) : D.val = Mutual S y := by
  funext z
  apply propext
  have paths := ((recovery_iff D.property).mp D.property).1
  exact ⟨fun hz => ⟨paths y z hy hz,paths z y hz hy⟩,candidate_closed D.property hy⟩

/-- A single inherited successor may include new members. It exists
    uniquely iff all recipients lie in one recurrent class, given two
    distinct recipients. Other inherited blocks would overlap it. -/
theorem unique_successor_iff {i j : W} (hi : recipients H C i) (hj : recipients H C j)
    (ne : i ≠ j) :
    (∃ D : Block S, (∀ y, recipients H C y → D.val y) ∧
      ∀ E : Block S, Inherits H C E → E = D) ↔
    ∀ x y, recipients H C x → recipients H C y → Mutual S x y := by
  constructor
  · rintro ⟨D,cover,_⟩ x y hx hy
    exact (block_at D (cover x hx)) ▸ cover y hy
  · intro connected
    let D : Block S := ⟨Mutual S i,i,j,ne,connected i j hi hj,rfl⟩
    have cover : ∀ y, recipients H C y → D.val y := fun y => connected i y hi
    refine ⟨D,cover,?_⟩
    intro E inh
    obtain ⟨y,hy,ey⟩ := (inherits_recipient H C E).mp inh
    exact Subtype.ext ((block_at E ey).trans (block_at D (cover y hy)).symm)

/-- Exact transfer of membership additionally forbids recruiting outsiders. -/
theorem exact_turnover_iff {i j : W} (hi : recipients H C i) (hj : recipients H C j)
    (ne : i ≠ j) :
    Candidate S (recipients H C) ↔
      (∀ x y, recipients H C x → recipients H C y → Reach S x y) ∧
      (∀ x y, recipients H C x → Mutual S x y → recipients H C y) := by
  constructor
  · intro h
    refine ⟨?_,fun _ _ => candidate_closed h⟩
    intro x y hx hy
    have eq := block_at (S := S) ⟨_,h⟩ hx
    change recipients H C = Mutual S x at eq
    rw [eq] at hy
    exact hy.1
  · rintro ⟨paths,closed⟩
    refine ⟨i,j,ne,⟨paths i j hi hj,paths j i hj hi⟩,?_⟩
    funext y
    exact propext ⟨fun hy => ⟨paths i y hi hy,paths y i hy hi⟩,closed i y hi⟩

/-- Witnesses alone do not prevent a split, even with total handoff.
    The two copies have disjoint carriers inside the new window. -/
theorem split_successors (C : Block R) :
    ∃ H : V → Bool × V → Prop, ∃ S : Bool × V → Bool × V → Prop,
      (∀ x, ∃ y, H x y) ∧
      ∃ D E : Block S, D ≠ E ∧ Inherits H C D ∧ Inherits H C E := by
  let H := fun (x : V) (y : Bool × V) => x = y.2
  let S := fun (x y : Bool × V) => x.1 = y.1
  obtain ⟨a,b,ne,_,eq⟩ := C.property
  have ca : C.val a := eq.symm ▸ (mutual_equivalence R).refl a
  let B : Bool → Block S := fun t =>
    ⟨Mutual S (t,a),(t,a),(t,b),fun e => ne (congrArg Prod.snd e),
      ⟨.edge rfl,.edge rfl⟩,rfl⟩
  have inh : ∀ t, Inherits H C (B t) :=
    fun t => ⟨a,(t,a),ca,(mutual_equivalence S).refl _,rfl⟩
  refine ⟨H,S,fun x => ⟨(false,x),rfl⟩,B false,B true,?_,inh _,inh _⟩
  intro same
  have f : (B false).val (false,a) := (mutual_equivalence S).refl _
  rw [same] at f
  have constant : ∀ {x y}, Reach S x y → x.1 = y.1 := by
    intro x y h
    induction h with
    | refl => rfl
    | step _ e ih => exact ih.trans e
  have impossible : true = false := constant f.1
  cases impossible

end IncidenceCore.Becoming
