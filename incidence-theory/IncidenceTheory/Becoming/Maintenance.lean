import IncidenceTheory.Becoming.Repair

/-! Repeated perturbations. A tick costs one unit (truncated at zero).
    Income is computed from survivors, and available on the next tick. -/
namespace IncidenceCore.Becoming.Response
universe u
abbrev Net (V : Type u) := V → V → Prop
variable {V : Type u} (A R : Net V) (damage : Nat → Net V → Net V)
  (income : Net V → Nat) (b : Nat)

def cycle : Nat → Net V × Nat
  | 0 => (R,b)
  | n+1 =>
    let s := cycle n
    let left := damage n s.1
    (pulse A left s.2, (s.2 - 1) + income left)

/-- The budget computed along the hypothetical fully maintained trace. -/
def balance : Nat → Nat
  | 0 => b
  | n+1 => balance n - 1 + income (damage n R)

def Maintained (n : Nat) :=
  ∀ k, k ≤ n → (cycle A R damage income b k).1 = R

theorem balance_correct {n : Nat} (h : Maintained A R damage income b n) :
    (cycle A R damage income b n).2 = balance R damage income b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun k le => h k (by omega))
    simp only [cycle,balance,prev,h n (by omega)]

variable {A R damage income b}

/-- Exact prefix criterion, including idle ticks and total loss. -/
theorem maintained_iff (closed : Closed A R) (ok : ∀ x y, R x y → A x y)
    (sub : ∀ k x y, damage k R x y → R x y) (income : Net V → Nat) (b n : Nat) :
    Maintained A R damage income b n ↔
      ∀ k, k < n → damage k R = R ∨
        (0 < balance R damage income b k ∧ Repairable R (damage k R)) := by
  constructor
  · intro h k lt
    have prior : Maintained A R damage income b k := fun i le => h i (by omega)
    have step := h (k+1) lt
    simp only [cycle, balance_correct _ _ _ _ _ prior, prior k (Nat.le_refl k)] at step
    exact (restore_iff closed ok (sub k) _).mp step
  · intro cond
    induction n with
    | zero =>
      intro k le
      have : k = 0 := by omega
      subst k; rfl
    | succ n ih =>
      have prior := ih (fun i lt => cond i (by omega))
      intro k le
      by_cases h : k ≤ n
      · exact prior k h
      · have eq : k = n + 1 := by omega
        subst k
        simp only [cycle, balance_correct _ _ _ _ _ prior, prior n (Nat.le_refl n)]
        exact (restore_iff closed ok (sub n) _).mpr (cond n (by omega))

theorem finite_reserve_iff (closed : Closed A R) (ok : ∀ x y, R x y → A x y)
    (sub : ∀ k x y, damage k R x y → R x y)
    (hit : ∀ k, damage k R ≠ R) (rev : ∀ k, Repairable R (damage k R)) (b n : Nat) :
    Maintained A R damage (fun _ => 0) b n ↔ n ≤ b := by
  have funds : ∀ k, balance R damage (fun _ => 0) b k = b - k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [balance,ih]; omega
  rw [maintained_iff closed ok sub]
  constructor
  · intro h
    by_cases le : n ≤ b
    · exact le
    · have pos := ((h b (by omega)).resolve_left (hit b)).1
      rw [funds] at pos
      omega
  · intro le k lt
    exact .inr ⟨by rw [funds]; omega,rev k⟩

theorem renewable (closed : Closed A R) (ok : ∀ x y, R x y → A x y)
    (sub : ∀ k x y, damage k R x y → R x y)
    (rev : ∀ k, Repairable R (damage k R)) (start : 0 < b)
    (gain : ∀ k, 0 < income (damage k R)) (n : Nat) :
    Maintained A R damage income b n := by
  rw [maintained_iff closed ok sub]
  intro k _
  refine .inr ⟨?_,rev k⟩
  cases k with
  | zero => exact start
  | succ k => rw [balance]; exact Nat.add_pos_right _ (gain k)

/-- Combine generation and maintenance without supplying any target block
    to the update. Damage starts after the generation round. -/
theorem generated_maintained (dag : AntisymmReach R) (ok : ∀ x y, R x y → A x y)
    {fuel : Nat} (enabled : Enabled A R fuel) (reserve : 0 < b)
    (sub : ∀ k x y, damage k (pulse A R fuel) x y → pulse A R fuel x y)
    (rev : ∀ k, Repairable (pulse A R fuel) (damage k (pulse A R fuel)))
    (gain : ∀ k, 0 < income (damage k (pulse A R fuel))) :
    ∃ C, ∀ n, Candidate (cycle A (pulse A R fuel) damage income b n).1 C := by
  obtain ⟨C,h⟩ := (pulse_birth_iff dag fuel).mpr enabled
  have admit : ∀ x y, pulse A R fuel x y → A x y :=
    fun x y e => e.elim (ok x y) (fun p => p.2.2)
  refine ⟨C,fun n => ?_⟩
  rw [renewable (generated_closed A R enabled.1) admit sub rev reserve gain n n (Nat.le_refl n)]
  exact h

end IncidenceCore.Becoming.Response
