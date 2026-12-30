import IncidenceTheory.Becoming.Realization

/-! One explicit endogenous law. A unit of fuel licenses one parallel
    response round, independently of the number of active pairs. -/
namespace IncidenceCore.Becoming.Response
universe u
variable {V : Type u} {A R : V → V → Prop}

def pulse (A R : V → V → Prop) (fuel : Nat) (x y : V) :=
  R x y ∨ (0 < fuel ∧ R y x ∧ A x y)

def run (A R : V → V → Prop) (budget : Nat) : Nat → V → V → Prop
  | 0 => R
  | n+1 => pulse A (run A R budget n) (budget - n)

theorem run_allowed (ok : ∀ x y, R x y → A x y) (b n : Nat) :
    ∀ x y, run A R b n x y → A x y := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    intro x y h
    exact h.elim (ih x y) (fun p => p.2.2)

/-- Reply to a reply cannot introduce a third direction. -/
theorem saturated (A R : V → V → Prop) (b n : Nat) :
    run A R b (n+1) = pulse A R b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih]
    funext x y
    apply propext
    refine ⟨?_, Or.inl⟩
    rintro (e | ⟨pos,rev | rev,ok⟩)
    · exact e
    · exact .inr ⟨by omega,rev,ok⟩
    · exact .inl rev.2.1

/-- General obstruction for rules that need some prior event, even
    if the rule varies in time. -/
theorem no_seed {trace : Nat → V → V → Prop}
    (empty : ∀ x y, ¬ trace 0 x y)
    (needs : ∀ n x y, trace (n+1) x y → ∃ i j, trace n i j) :
    ∀ n x y, ¬ trace n x y := by
  intro n
  induction n with
  | zero => exact empty
  | succ n ih =>
    intro x y e
    obtain ⟨i,j,h⟩ := needs n x y e
    exact ih i j h

theorem empty_run (A : V → V → Prop) (b : Nat) :
    ∀ n x y, ¬ run A (fun _ _ => False) b n x y := by
  apply no_seed (fun _ _ h => h)
  intro n x y e
  exact e.elim (fun p => ⟨x,y,p⟩) (fun p => ⟨y,x,p.2.1⟩)

def Enabled (A R : V → V → Prop) (b : Nat) :=
  0 < b ∧ ∃ x y, x ≠ y ∧ R x y ∧ A y x

theorem pulse_birth_iff (dag : AntisymmReach R) (b : Nat) :
    (∃ C, Candidate (pulse A R b) C) ↔ Enabled A R b := by
  constructor
  · intro birth
    apply Classical.byContradiction
    intro blocked
    have same : pulse A R b = R := by
      funext x y
      apply propext
      refine ⟨?_,Or.inl⟩
      rintro (e | ⟨pos,rev,ok⟩)
      · exact e
      · by_cases eq : y = x
        · subst y; exact rev
        · exact False.elim (blocked ⟨pos,y,x,eq,rev,ok⟩)
    rw [same] at birth
    exact no_candidate_iff.mpr dag birth
  · rintro ⟨pos,x,y,ne,e,ok⟩
    exact exists_candidate_iff.mpr ⟨x,y,ne,.edge (.inl e),.edge (.inr ⟨pos,e,ok⟩)⟩

variable {I Role T : Type u} [DecidableEq I] (inc : Incidence I Role T) (c : I)
def allowed (x y : I) := inc.resonance x c y

/-- The seed specifies actual initial records only. The middle role
    and the response policy are fixed before running the experiment. -/
def history (seed : I → I → Prop) (b : Nat)
    (ok : ∀ x y, seed x y → allowed inc c x y) : History inc where
  occurs n x j y := j = c ∧ run (allowed inc c) seed b n x y
  admitted := by
    rintro n x j y ⟨rfl,h⟩
    exact run_allowed ok b n x y h

def ports (r : I × I × I) (target : Bool) := if target then r.2.2 else r.1

/-- Projection reflects distinct positions, even though inactive labels
    need not have any position in this particular window. -/
theorem project_birth (h : History inc) (n : Nat)
    {S : I → I → Prop} (project : ∀ x j y, h.occurs n x j y → S x y)
    (birth : ∃ C, Candidate (h.window n ports).flow C) :
    ∃ C, Candidate S C := by
  let p := h.window n ports
  let label : p.Position → I :=
    Quot.lift (fun r => ports r.1.val r.2) (fun _ _ eq => eq)
  have inj : ∀ a b, label a = label b → a = b := by
    intro a b
    induction a using Quot.ind with
    | _ i =>
      induction b using Quot.ind with
      | _ j => exact fun e => Quot.sound e
  have maps : ∀ i j, p.flow i j → S (label i) (label j) := by
    rintro _ _ ⟨_,e,rfl,rfl⟩
    exact project _ _ _ e.property
  obtain ⟨x,y,ne,f,g⟩ := exists_candidate_iff.mp birth
  exact exists_candidate_iff.mpr
    ⟨label x,label y,fun e => ne (inj x y e),f.map label maps,g.map label maps⟩

variable (seed : I → I → Prop) (b : Nat) (ok : ∀ x y, seed x y → allowed inc c x y)

theorem initial_absent (dag : AntisymmReach seed) :
    ¬ ∃ C, Candidate ((history inc c seed b ok).window 0 ports).flow C :=
  fun h => no_candidate_iff.mpr dag
    (project_birth inc (history inc c seed b ok) 0 (fun _ _ _ e => e.2) h)

/-- Exact criterion on realized ports, for every positive time. -/
theorem window_birth_iff (dag : AntisymmReach seed) (n : Nat) :
    (∃ C, Candidate ((history inc c seed b ok).window (n+1) ports).flow C) ↔
      Enabled (allowed inc c) seed b := by
  let h := history inc c seed b ok
  have sat := saturated (allowed inc c) seed b n
  constructor
  · intro birth
    have projected : ∃ C, Candidate (run (allowed inc c) seed b (n+1)) C :=
      project_birth inc h _ (fun _ _ _ e => e.2) birth
    rw [sat] at projected
    exact (pulse_birth_iff dag b).mp projected
  · rintro ⟨pos,x,y,ne,e,rev⟩
    have pair : run (allowed inc c) seed b (n+1) x y ∧
        run (allowed inc c) seed b (n+1) y x := by
      rw [sat]
      exact ⟨.inl e,.inr ⟨pos,e,rev⟩⟩
    let f : h.RecordAt (n+1) := ⟨(x,c,y),rfl,pair.1⟩
    let g : h.RecordAt (n+1) := ⟨(y,c,x),rfl,pair.2⟩
    exact History.reciprocal_birth ports f g rfl rfl ne

end IncidenceCore.Becoming.Response
