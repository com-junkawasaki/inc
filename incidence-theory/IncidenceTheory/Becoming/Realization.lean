import IncidenceTheory.Becoming.Inheritance

namespace IncidenceCore.Becoming.History
universe u
variable {I Role T : Type u} [DecidableEq I] {inc : Incidence I Role T}
variable {h : History inc} {t : Nat} {V : Type u}

/-- Two realized records with reversed, distinct port values suffice.
    Port labels only specify a local join, not the resulting block. -/
theorem reciprocal_birth (port : (I × I × I) → Bool → V)
    (e f : h.RecordAt t)
    (back : port e.val true = port f.val false)
    (forth : port f.val true = port e.val false)
    (ne : port e.val false ≠ port e.val true) :
    ∃ C, Candidate (h.window t port).flow C := by
  let p := h.window t port
  let x := p.place (e,false)
  let y := p.place (e,true)
  let label : p.Position → V := Quot.lift (fun r => port r.1.val r.2) (fun _ _ eq => eq)
  have diff : x ≠ y := fun eq => ne (congrArg label eq)
  exact exists_candidate_iff.mpr ⟨x,y,diff,
    .edge ⟨diff,e,rfl,rfl⟩, .edge ⟨Ne.symm diff,f,Quot.sound back.symm,Quot.sound forth⟩⟩

/-- The same fixed Inc admits both an empty window and a window with
    a nontrivial block. Neither history supplies any block identifiers. -/
theorem change_without_individual_ids (inc : Incidence I Role T)
    (a b c : I) (ne : a ≠ b) (hab : inc.resonance a c b) (hba : inc.resonance b c a) :
    ∃ h : History inc, ∃ port : (I × I × I) → Bool → I,
      (¬ ∃ C, Candidate (h.window 0 port).flow C) ∧
      (∃ C, Candidate (h.window 1 port).flow C) := by
  let h : History inc := {
    occurs := fun n i j k => n = 1 ∧ ((i,j,k) = (a,c,b) ∨ (i,j,k) = (b,c,a))
    admitted := by
      rintro n i j k ⟨_,e | e⟩
      · cases e; exact hab
      · cases e; exact hba }
  let port : (I × I × I) → Bool → I := fun r target => if target then r.2.2 else r.1
  refine ⟨h,port,empty_window h 0 port (fun _ _ _ p => Nat.zero_ne_one p.1),?_⟩
  let e : h.RecordAt 1 := ⟨(a,c,b),rfl,.inl rfl⟩
  let f : h.RecordAt 1 := ⟨(b,c,a),rfl,.inr rfl⟩
  exact reciprocal_birth port e f rfl rfl ne

end IncidenceCore.Becoming.History
