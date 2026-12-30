import IncidenceTheory.Becoming.Port

/-! SCCs as one testable policy. Mutual reach is distinct from boundary bisimilarity. -/
namespace IncidenceCore.Becoming
universe u v
variable {V : Type u} {W : Type v} {R S : V → V → Prop}

inductive Reach (R : V → V → Prop) (x : V) : V → Prop
  | refl : Reach R x x
  | step {y z} : Reach R x y → R y z → Reach R x z

variable {x y z : V}

theorem Reach.edge (h : R x y) : Reach R x y := .step .refl h

theorem Reach.trans (a : Reach R x y) (b : Reach R y z) : Reach R x z := by
  induction b with
  | refl => exact a
  | step _ r ih => exact ih.step r

theorem Reach.map {T : W → W → Prop} (f : V → W)
    (pres : ∀ a b, R a b → T (f a) (f b)) (h : Reach R x y) : Reach T (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact ih.step (pres _ _ e)

def Mutual (R : V → V → Prop) (x y : V) := Reach R x y ∧ Reach R y x

theorem mutual_equivalence (R : V → V → Prop) : Equivalence (Mutual R) :=
  ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2,h.1⟩,
   fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

/-- Acyclic modulo self loops, which never witness a non-singleton component. -/
def AntisymmReach (R : V → V → Prop) := ∀ ⦃x y⦄, Mutual R x y → x = y

/-- An admissible block relation has internally connected classes and no
    return trip between distinct classes. Express the second condition by
    allowing free movement along the proposed identifications. -/
structure Decomposition (R S : V → V → Prop) : Prop where
  equiv : Equivalence S
  internal : ∀ ⦃x y⦄, S x y → Mutual R x y
  separated : ∀ ⦃x y⦄, Mutual (fun i j => R i j ∨ S i j) x y → S x y

theorem collapse_reach (h : Reach (fun i j => R i j ∨ Mutual R i j) x y) :
    Reach R x y := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact ih.trans (e.elim Reach.edge And.left)

theorem decomposition_iff : Decomposition R S ↔ S = Mutual R := by
  constructor
  · intro d
    funext i j
    apply propext
    refine ⟨fun a => d.internal a, fun h => d.separated ?_⟩
    exact ⟨h.1.map id (fun _ _ => Or.inl), h.2.map id (fun _ _ => Or.inl)⟩
  · rintro rfl
    exact ⟨mutual_equivalence _, fun _ _ h => h, fun _ _ h =>
      ⟨collapse_reach h.1, collapse_reach h.2⟩⟩

def Candidate (R : V → V → Prop) (C : V → Prop) :=
  ∃ x y, x ≠ y ∧ Mutual R x y ∧ C = Mutual R x

theorem exists_candidate_iff :
    (∃ C, Candidate R C) ↔ ∃ x y, x ≠ y ∧ Reach R x y ∧ Reach R y x := by
  constructor
  · rintro ⟨_, x, y, ne, h, _⟩
    exact ⟨x, y, ne, h⟩
  · rintro ⟨x, y, ne, h⟩
    exact ⟨_, x, y, ne, h, rfl⟩

theorem no_candidate_iff : (¬ ∃ C, Candidate R C) ↔ AntisymmReach R := by
  rw [exists_candidate_iff]
  exact ⟨fun h i j m => Classical.byContradiction fun ne => h ⟨i,j,ne,m⟩,
    fun h ⟨_,_,ne,m⟩ => ne (h m)⟩

/-- A change of labels preserving edges both ways preserves all memberships. -/
theorem mutual_rename {T : W → W → Prop} (f : V → W) (g : W → V)
    (inv : ∀ i, g (f i) = i)
    (pres : ∀ i j, R i j → T (f i) (f j))
    (back : ∀ i j, T i j → R (g i) (g j)) :
    Mutual R x y ↔ Mutual T (f x) (f y) := by
  refine ⟨fun h => ⟨h.1.map f pres, h.2.map f pres⟩, fun h => ?_⟩
  have m : Mutual R (g (f x)) (g (f y)) := ⟨h.1.map g back, h.2.map g back⟩
  rwa [inv, inv] at m

end IncidenceCore.Becoming
