import IncidenceTheory.Becoming.Individuation

namespace IncidenceCore.Becoming
universe u
variable {V : Type u} {R : V → V → Prop} {a b x y : V}

def Insert (R : V → V → Prop) (a b x y : V) := R x y ∨ (x = a ∧ y = b)
def Corridor (R : V → V → Prop) (a b x : V) := Reach R b x ∧ Reach R x a

theorem reach_insert_iff :
    Reach (Insert R a b) x y ↔ Reach R x y ∨ (Reach R x a ∧ Reach R b y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | step _ e ih =>
      rcases e with old | ⟨rfl, rfl⟩
      · rcases ih with p | ⟨p,q⟩
        · exact .inl (p.step old)
        · exact .inr ⟨p,q.step old⟩
      · exact .inr ⟨ih.elim id And.left, .refl⟩
  · have lift : ∀ {s t}, Reach R s t → Reach (Insert R a b) s t :=
      fun h => h.map id (fun _ _ e => Or.inl e)
    rintro (p | ⟨p,q⟩)
    · exact lift p
    · exact ((lift p).step (z := b) (.inr ⟨rfl,rfl⟩)).trans (lift q)

/-- Even when cycles already exist, only the return corridor can merge classes. -/
theorem mutual_insert_iff :
    Mutual (Insert R a b) x y ↔
      Mutual R x y ∨ (Corridor R a b x ∧ Corridor R a b y) := by
  unfold Mutual
  rw [reach_insert_iff, reach_insert_iff]
  constructor
  · rintro ⟨p | ⟨xa,by'⟩, q | ⟨ya,bx⟩⟩
    · exact .inl ⟨p,q⟩
    · exact .inr ⟨⟨bx,p.trans ya⟩, bx.trans p, ya⟩
    · exact .inr ⟨⟨by'.trans q,xa⟩, by',q.trans xa⟩
    · exact .inr ⟨⟨bx,xa⟩, by',ya⟩
  · rintro (⟨p,q⟩ | ⟨⟨bx,xa⟩,by',ya⟩)
    · exact ⟨.inl p, .inl q⟩
    · exact ⟨.inr ⟨xa,by'⟩, .inr ⟨ya,bx⟩⟩

theorem first_birth (dag : AntisymmReach R) (ne : a ≠ b) (C : V → Prop) :
    Candidate (Insert R a b) C ↔ Reach R b a ∧ C = Corridor R a b := by
  have cls : ∀ i, Corridor R a b i → Mutual (Insert R a b) i = Corridor R a b := by
    intro i hi
    funext j
    apply propext
    rw [mutual_insert_iff]
    exact ⟨fun p => p.elim (fun m => dag m ▸ hi) And.right, fun hj => .inr ⟨hi,hj⟩⟩
  constructor
  · rintro ⟨i,j,neq,m,rfl⟩
    have both := (mutual_insert_iff.mp m).resolve_left (fun p => neq (dag p))
    exact ⟨both.1.1.trans both.1.2, cls i both.1⟩
  · rintro ⟨p,rfl⟩
    have ha : Corridor R a b a := ⟨p,.refl⟩
    exact ⟨a,b,ne,mutual_insert_iff.mpr (.inr ⟨ha,.refl,p⟩),(cls a ha).symm⟩

theorem first_birth_iff (dag : AntisymmReach R) (ne : a ≠ b) :
    (∃ C, Candidate (Insert R a b) C) ↔ Reach R b a :=
  ⟨fun ⟨_,h⟩ => ((first_birth dag ne _).mp h).1,
    fun p => ⟨_,(first_birth dag ne _).mpr ⟨p,rfl⟩⟩⟩

end IncidenceCore.Becoming
