import IncidenceTheory.Becoming.DerivedBoundary

/-! Structural resilience and recovery are distinct from autonomous repair. -/
namespace IncidenceCore.Becoming
universe u
variable {V : Type u} {R S : V → V → Prop} {a b : V}

def Drop (R : V → V → Prop) (a b x y : V) := R x y ∧ ¬(x = a ∧ y = b)

/-- In a recurrent component, a failed link is redundant precisely when
    its source can still reach its target. No finite choice of paths required. -/
theorem failure_preserves_iff (m : Mutual R a b) :
    Mutual (Drop R a b) = Mutual R ↔ Reach (Drop R a b) a b := by
  constructor
  · intro h
    rw [← h] at m
    exact m.1
  · intro alt
    have replace : ∀ ⦃x y⦄, Reach R x y → Reach (Drop R a b) x y := by
      intro x y p
      induction p with
      | refl => exact .refl
      | @step i j _ e ih =>
        by_cases cut : i = a ∧ j = b
        · rcases cut with ⟨rfl,rfl⟩
          exact ih.trans alt
        · exact ih.step ⟨e,cut⟩
    have forget : ∀ ⦃x y⦄, Reach (Drop R a b) x y → Reach R x y :=
      fun _ _ p => p.map id (fun _ _ e => e.1)
    funext x y
    exact propext ⟨fun h => ⟨forget h.1,forget h.2⟩, fun h => ⟨replace h.1,replace h.2⟩⟩

/-- A repair may use different links. It must restore all internal routes,
    and must not absorb an exterior position into the component. -/
theorem recovery_iff {C : V → Prop} (old : Candidate R C) :
    Candidate S C ↔
      (∀ i j, C i → C j → Reach S i j) ∧
      (∀ i j, C i → Mutual S i j → C j) := by
  constructor
  · intro new
    refine ⟨?_, fun _ _ => candidate_closed new⟩
    obtain ⟨_,_,_,_,rfl⟩ := new
    exact fun i j hi hj => hi.2.trans hj.1
  · rintro ⟨paths,closed⟩
    obtain ⟨a,b,ne,m,rfl⟩ := old
    have ha := (mutual_equivalence R).refl a
    refine ⟨a,b,ne,⟨paths a b ha m, paths b a m ha⟩,?_⟩
    funext i
    exact propext ⟨fun h => ⟨paths a i ha h, paths i a h ha⟩, closed a i ha⟩

/-- Rewiring only along currently reachable routes can never reconnect a
    lost path. This hypothesis is about the update rule, not about time. -/
theorem rewiring_no_new_paths {net : Nat → V → V → Prop} {m n : Nat}
    (le : m ≤ n) (locality : ∀ k, m ≤ k → k < n → ∀ x y, net (k+1) x y → Reach (net k) x y)
    {i j : V} (p : Reach (net n) i j) : Reach (net m) i j := by
  induction le with
  | refl => exact p
  | @step k mk ih =>
    apply ih (fun t mt tk => locality t mt (by omega))
    clear ih
    induction p with
    | refl => exact .refl
    | step _ e prev => exact prev.trans (locality k mk (Nat.lt_succ_self k) _ _ e)

/-- If a later snapshot restores the same block after a loss, some update
    must supply a link unsupported by the preceding reach relation. -/
theorem repair_requires_new_route {net : Nat → V → V → Prop} {m n : Nat}
    (le : m ≤ n) {C : V → Prop} (repaired : Candidate (net n) C)
    {i j : V} (hi : C i) (hj : C j) (lost : ¬ Reach (net m) i j) :
    ∃ k, m ≤ k ∧ k < n ∧ ∃ x y, net (k+1) x y ∧ ¬ Reach (net k) x y := by
  have path := ((recovery_iff repaired).mp repaired).1 i j hi hj
  apply Classical.byContradiction
  intro no
  apply lost
  apply rewiring_no_new_paths le _ path
  intro k mk kn x y edge
  exact Classical.byContradiction fun miss => no ⟨k,mk,kn,x,y,edge,miss⟩

/-- Toy identification limit: one trajectory can be generated either by
    carrying the state or by copying an input. A changed input separates them. -/
theorem passive_trace_ambiguous :
    ∃ f g : Bool → Bool → Bool,
      (∀ x, f x x = x ∧ g x x = x) ∧ f true false ≠ g true false :=
  ⟨fun x _ => x, fun _ u => u, fun _ => ⟨rfl,rfl⟩, by decide⟩

end IncidenceCore.Becoming
