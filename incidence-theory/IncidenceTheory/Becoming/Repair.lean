import IncidenceTheory.Becoming.Endogenous
import IncidenceTheory.Becoming.SelfMaintenance

/-! Damage may remove many links simultaneously. The update sees only
    survivors, admissibility and a budget. The target R is a test oracle. -/
namespace IncidenceCore.Becoming.Response
universe u
variable {V : Type u} {A R S : V → V → Prop}

/-- Stability under every permitted reverse response. -/
def Closed (A R : V → V → Prop) :=
  ∀ x y, R y x → A x y → R x y

theorem generated_closed (A R : V → V → Prop) {b : Nat} (pos : 0 < b) :
    Closed A (pulse A R b) := by
  rintro x y (e | e) ok
  · exact .inr ⟨pos,e,ok⟩
  · exact .inl e.2.1

def Repairable (R S : V → V → Prop) :=
  ∀ x y, R x y → ¬ S x y → S y x

theorem restore_iff (closed : Closed A R) (ok : ∀ x y, R x y → A x y)
    (sub : ∀ x y, S x y → R x y) (b : Nat) :
    pulse A S b = R ↔ S = R ∨ (0 < b ∧ Repairable R S) := by
  constructor
  · intro eq
    by_cases pos : 0 < b
    · refine .inr ⟨pos,fun x y old miss => ?_⟩
      have restored : pulse A S b x y := eq.symm ▸ old
      exact (restored.resolve_left miss).2.1
    · left
      rw [← eq]
      funext x y
      exact propext ⟨Or.inl,fun e => e.elim id (fun h => False.elim (pos h.1))⟩
  · intro h
    funext x y
    apply propext
    refine ⟨fun e => e.elim (sub x y) (fun p => closed x y (sub y x p.2.1) p.2.2),?_⟩
    intro old
    rcases h with same | ⟨pos,rev⟩
    · exact .inl (same.symm ▸ old)
    · by_cases kept : S x y
      · exact .inl kept
      · exact .inr ⟨pos,rev x y old kept,ok x y old⟩

/-- If both directions are removed, even arbitrarily much fuel cannot
    regenerate that pair in the unperturbed future. -/
theorem pair_extinct {x y : V} (f : ¬ S x y) (g : ¬ S y x) (A : V → V → Prop)
    (b n : Nat) : ¬ run A S b n x y := by
  cases n with
  | zero => exact f
  | succ n =>
    rw [saturated]
    exact fun e => e.elim f (fun p => g p.2.1)

theorem single_restore_iff (closed : Closed A R) (ok : ∀ x y, R x y → A x y)
    {x y : V} (ne : x ≠ y) (edge : R x y) (b : Nat) :
    pulse A (Drop R x y) b = R ↔ 0 < b ∧ R y x := by
  rw [restore_iff closed ok (fun _ _ h => h.1)]
  constructor
  · rintro (same | ⟨pos,rev⟩)
    · have kept : Drop R x y x y := same.symm ▸ edge
      exact False.elim (kept.2 ⟨rfl,rfl⟩)
    · exact ⟨pos,(rev x y edge (fun e => e.2 ⟨rfl,rfl⟩)).1⟩
  · rintro ⟨pos,back⟩
    right
    refine ⟨pos,?_⟩
    intro i j old miss
    have cut : i = x ∧ j = y :=
      Classical.byContradiction fun h => miss ⟨old,h⟩
    obtain ⟨rfl,rfl⟩ := cut
    exact ⟨back,fun h => ne h.2⟩

/-- When failure really breaks the block, a successful response restores
    membership even though the lost route did not survive. -/
theorem block_repair_iff (closed : Closed A R) (ok : ∀ x y, R x y → A x y)
    {x y : V} (ne : x ≠ y) (edge : R x y) (back : R y x)
    {C : V → Prop} (old : Candidate R C) (hx : C x) (hy : C y)
    (lost : ¬ Reach (Drop R x y) x y) (b : Nat) :
    Candidate (pulse A (Drop R x y) b) C ↔ 0 < b := by
  constructor
  · intro restored
    cases b with
    | zero =>
      have p := ((recovery_iff old).mp restored).1 x y hx hy
      exact False.elim (lost (p.map id (fun _ _ e =>
        e.elim id (fun h => False.elim (Nat.lt_irrefl 0 h.1)))))
    | succ n => exact Nat.succ_pos n
  · intro pos
    rw [(single_restore_iff closed ok ne edge b).mpr ⟨pos,back⟩]
    exact old

end IncidenceCore.Becoming.Response
