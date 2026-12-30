import IncidenceTheory.Becoming.Persistence

namespace IncidenceCore.Becoming
universe u
variable {V : Type u} {L : V → V → Prop} {t : V → Nat}

def Split (L : V → V → Prop) := ∃ x y z, L x y ∧ L x z ∧ y ≠ z
def Merge (L : V → V → Prop) := ∃ x y z, L y x ∧ L z x ∧ y ≠ z

theorem branching_obstruction (d : Dated L t) :
    (¬ ∃ P, ChainPartition L P) ↔ Split L ∨ Merge L := by
  rw [chainPartition_iff d]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    exact bad ⟨fun i j k a b => Classical.byContradiction fun ne =>
      no (.inl ⟨i,j,k,a,b,ne⟩), fun i j k a b => Classical.byContradiction fun ne =>
      no (.inr ⟨i,j,k,a,b,ne⟩)⟩
  · rintro (⟨_,_,_,a,b,ne⟩ | ⟨_,_,_,a,b,ne⟩) lin
    · exact ne (lin.1 a b)
    · exact ne (lin.2 a b)

def fork (x y : Nat) := x = 0 ∧ (y = 1 ∨ y = 2)

theorem fork_no_partition : ¬ ∃ P, ChainPartition fork P := by
  have d : Dated fork (fun i => if i = 0 then 0 else 1) := by
    rintro i j ⟨rfl,rfl | rfl⟩ <;> decide
  exact (branching_obstruction d).mpr
    (.inl ⟨0,1,2,⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,by decide⟩)

theorem merge_no_partition : ¬ ∃ P, ChainPartition (fun i j => fork j i) P := by
  have d : Dated (fun i j => fork j i) (fun i => if i = 0 then 1 else 0) := by
    rintro i j ⟨rfl,rfl | rfl⟩ <;> decide
  exact (branching_obstruction d).mpr
    (.inr ⟨0,1,2,⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,by decide⟩)

end IncidenceCore.Becoming
