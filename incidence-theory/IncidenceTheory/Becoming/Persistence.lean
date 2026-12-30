import IncidenceTheory.Becoming.Realization

/-! A node here is one dated occurrence of a block. No cross-time ID is supplied.
A chain partition must retain every edge, including isolated nodes by reflexivity. -/
namespace IncidenceCore.Becoming
universe u
variable {V : Type u} {L S : V → V → Prop} {x y z : V}

def ComparableBy (L : V → V → Prop) (x y : V) := Reach L x y ∨ Reach L y x

def LinearHandoff (L : V → V → Prop) : Prop :=
  (∀ ⦃x y z⦄, L x y → L x z → y = z) ∧
  (∀ ⦃x y z⦄, L y x → L z x → y = z)

structure ChainPartition (L S : V → V → Prop) : Prop where
  equiv : Equivalence S
  retains : ∀ ⦃x y⦄, L x y → S x y
  chain : ∀ ⦃x y⦄, S x y → ComparableBy L x y

theorem Reach.reverse (p : Reach L x y) : Reach (fun a b => L b a) y x := by
  induction p with
  | refl => exact .refl
  | step _ e ih => exact (Reach.edge (R := fun a b => L b a) e).trans ih

theorem ComparableBy.flip (p : ComparableBy L x y) : ComparableBy L y x := p.symm

theorem comparable_step (lin : LinearHandoff L) (p : ComparableBy L x y)
    (e : L y z) : ComparableBy L x z := by
  rcases p with f | b
  · exact .inl (f.step e)
  · have cut : ∀ {w}, Reach L y w → w = y ∨ Reach L z w := by
      intro w r
      induction r with
      | refl => exact .inl rfl
      | step _ edge ih =>
        rcases ih with rfl | q
        · exact .inr ((lin.1 e edge) ▸ Reach.refl)
        · exact .inr (q.step edge)
    rcases cut b with rfl | q
    · exact .inl (.edge e)
    · exact .inr q

theorem comparable_trans (lin : LinearHandoff L)
    (p : ComparableBy L x y) (q : ComparableBy L y z) : ComparableBy L x z := by
  have extend : ∀ {R : V → V → Prop}, LinearHandoff R →
      ComparableBy R x y → Reach R y z → ComparableBy R x z := by
    intro R h c r
    clear p q
    induction r with
    | refl => exact c
    | step _ e ih => exact comparable_step h ih e
  rcases q with f | b
  · exact extend lin p f
  · have h : LinearHandoff (fun i j => L j i) := ⟨lin.2,lin.1⟩
    have c : ComparableBy (fun i j => L j i) x y :=
      p.elim (fun r => .inr r.reverse) (fun r => .inl r.reverse)
    exact (extend h c b.reverse).elim (fun r => .inr r.reverse) (fun r => .inl r.reverse)

theorem chainPartition_unique (p : ChainPartition L S) : S = ComparableBy L := by
  have lift : ∀ {i j}, Reach L i j → S i j := by
    intro i j h
    induction h with
    | refl => exact p.equiv.refl _
    | step _ e ih => exact p.equiv.trans ih (p.retains e)
  funext i j
  exact propext ⟨fun h => p.chain h, fun h =>
    h.elim (fun a => lift a) (fun b => p.equiv.symm (lift b))⟩

theorem chainPartition_exists (lin : LinearHandoff L) :
    ChainPartition L (ComparableBy L) :=
  ⟨⟨fun _ => .inl .refl, fun h => h.flip, fun p q => comparable_trans lin p q⟩,
    fun _ _ e => .inl (.edge e), fun _ _ h => h⟩

def Dated (L : V → V → Prop) (t : V → Nat) := ∀ ⦃i j⦄, L i j → t j = t i + 1

theorem Reach.date {t : V → Nat} (d : Dated L t) (p : Reach L x y) :
    x = y ∨ t x < t y := by
  induction p with
  | refl => exact .inl rfl
  | step _ e ih =>
    right
    rw [d e]
    rcases ih with rfl | h <;> omega

theorem chainPartition_iff {t : V → Nat} (d : Dated L t) :
    (∃ P, ChainPartition L P) ↔ LinearHandoff L := by
  refine ⟨?_, fun lin => ⟨_,chainPartition_exists lin⟩⟩
  rintro ⟨P,p⟩
  have same : ∀ {i j}, P i j → t i = t j → i = j := by
    intro i j h eq
    rcases p.chain h with f | b
    · exact (f.date d).resolve_right (by omega)
    · exact ((b.date d).resolve_right (by omega)).symm
  constructor
  · intro i j k a b
    exact same (p.equiv.trans (p.equiv.symm (p.retains a)) (p.retains b))
      ((d a).trans (d b).symm)
  · intro i j k a b
    exact same (p.equiv.trans (p.retains a) (p.equiv.symm (p.retains b)))
      (Nat.add_right_cancel ((d a).symm.trans (d b)))

end IncidenceCore.Becoming
