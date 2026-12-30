import IncidenceTheory.Becoming.EmergentTime

/-! Calibrated directed paths. Durations are supplied nonnegative counts;
    no unit is inferred from the order of observations. -/
namespace IncidenceCore.Becoming
universe u
variable {V : Type u} {R : V → V → Prop} {w : V → V → Nat} {o x y : V}

inductive Timed (R : V → V → Prop) (w : V → V → Nat) (start : V) : V → Nat → Prop
  | here : Timed R w start start 0
  | step {i j n} : Timed R w start i n → R i j → Timed R w start j (n + w i j)

def Calibrated (R : V → V → Prop) (w : V → V → Nat) (t : V → Nat) :=
  ∀ x y, R x y → t y = t x + w x y

def Consistent (R : V → V → Prop) (w : V → V → Nat) (o : V) :=
  ∀ y m n, Timed R w o y m → Timed R w o y n → m = n

theorem timed_exists (w : V → V → Nat) (p : Reach R x y) : ∃ n, Timed R w x y n := by
  induction p with
  | refl => exact ⟨0,.here⟩
  | step _ e ih =>
    obtain ⟨n,q⟩ := ih
    exact ⟨_,q.step e⟩

theorem timed_sum {t : V → Nat} (ht : Calibrated R w t) {n : Nat}
    (p : Timed R w x y n) : t y = t x + n := by
  induction p with
  | here => rfl
  | step _ e ih => rw [ht _ _ e,ih,Nat.add_assoc]

/-- The origin fixes the additive freedom. No finite graph hypothesis. -/
theorem calibrated_iff (root : ∀ z, Reach R o z) (w : V → V → Nat) :
    (∃ t, Calibrated R w t ∧ t o = 0 ∧
      ∀ s, Calibrated R w s → s o = 0 → s = t) ↔ Consistent R w o := by
  constructor
  · rintro ⟨t,h,_,_⟩ z m n p q
    exact Nat.add_left_cancel ((timed_sum h p).symm.trans (timed_sum h q))
  · intro agree
    let t := fun z => Classical.choose (timed_exists w (root z))
    have path : ∀ z, Timed R w o z (t z) :=
      fun z => Classical.choose_spec (timed_exists w (root z))
    refine ⟨t,fun i j e => agree j _ _ (path j) ((path i).step e),
      agree o _ _ (path o) .here,?_⟩
    intro s hs zero
    funext z
    rw [timed_sum hs (path z),zero,Nat.zero_add]

theorem calibrated_stage {t : V → Nat} (ht : Calibrated R w t) :
    ∃ c : Stage R → Nat, (∀ i, c (stage R i) = t i) ∧
      (∀ a b, precedes R a b → c a ≤ c b) ∧
      ∀ d : Stage R → Nat, (∀ i, d (stage R i) = t i) → d = c :=
  clock_factor R t (fun i j e => by rw [ht i j e]; exact Nat.le_add_right _ _)

theorem return_cost_zero {t : V → Nat} (ht : Calibrated R w t)
    (edge : R x y) (back : Reach R y x) : w x y = 0 := by
  obtain ⟨n,p⟩ := timed_exists w back
  have f := ht x y edge
  have g := timed_sum ht p
  omega

/-- Acyclicity is insufficient. Direct and indirect routes on the same
    three positions disagree even with strictly positive unit costs. -/
theorem inconsistent_shortcut :
    AntisymmReach (fun i j : Nat => i < j) ∧
    ¬ ∃ t, Calibrated (fun i j : Nat => i < j) (fun _ _ => 1) t := by
  have le : ∀ {i j : Nat}, Reach (fun a b => a < b) i j → i ≤ j := by
    intro i j p
    induction p with
    | refl => exact Nat.le_refl _
    | step _ e ih => exact Nat.le_trans ih (Nat.le_of_lt e)
  refine ⟨fun _ _ h => Nat.le_antisymm (le h.1) (le h.2),?_⟩
  rintro ⟨t,h⟩
  have a : t 1 = t 0 + 1 := h 0 1 (by decide)
  have b : t 2 = t 1 + 1 := h 1 2 (by decide)
  have c : t 2 = t 0 + 1 := h 0 2 (by decide)
  omega

end IncidenceCore.Becoming
