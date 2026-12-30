import IncidenceTheory.Becoming.Maintenance

/-! Compare two specified mechanisms. The external model retains survivors
    and unions them with a prerecorded input. The internal model uses pulse
    and ignores this channel. Neither model observes the other's state. -/
namespace IncidenceCore.Becoming.Response
universe u
variable {V : Type u} (A R : Net V) (damage : Nat → Net V → Net V)
  (income : Net V → Nat) (b : Nat)

def external (input : Nat → Net V) : Nat → Net V
  | 0 => R
  | n+1 => fun x y => damage n (external input n) x y ∨ input n x y

/-- Schedule fixed from the reference trace before performing the experiment. -/
def replay (n : Nat) : Net V :=
  let s := cycle A R damage income b n
  let left := damage n s.1
  fun x y => 0 < s.2 ∧ left y x ∧ A x y ∧ ¬ left x y

theorem replay_exact (n : Nat) :
    external R damage (replay A R damage income b) n =
      (cycle A R damage income b n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [external,ih,cycle]
    funext x y
    apply propext
    simp only [pulse,replay]
    constructor
    · rintro (e | ⟨p,r,a,_⟩)
      · exact .inl e
      · exact .inr ⟨p,r,a⟩
    · rintro (e | ⟨p,r,a⟩)
      · exact .inl e
      · by_cases h : damage n (cycle A R damage income b n).1 x y
        · exact .inl h
        · exact .inr ⟨p,r,a,h⟩

theorem replay_necessary (input : Nat → Net V)
    (matchesAll : ∀ n, external R damage input n = (cycle A R damage income b n).1)
    (n : Nat) (x y : V) (e : replay A R damage income b n x y) :
    input n x y := by
  have next := matchesAll (n+1)
  rw [external,matchesAll n,cycle] at next
  have fired : pulse A (damage n (cycle A R damage income b n).1)
      (cycle A R damage income b n).2 x y := .inr ⟨e.1,e.2.1,e.2.2.1⟩
  have h := congrFun (congrFun next x) y
  exact (h.mpr fired).resolve_left e.2.2.2

/-- Suppress external input at exactly the selected round. -/
def clamp (input : Nat → Net V) (k n : Nat) (x y : V) := n ≠ k ∧ input n x y

theorem clamped_before (input : Nat → Net V) {k n : Nat} (le : n ≤ k) :
    external R damage (clamp input k) n = external R damage input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [external,ih (by omega)]
    simp [clamp,show n ≠ k by omega]

theorem clamped_step (k : Nat) :
    external R damage (clamp (replay A R damage income b) k) (k+1) =
      damage k (cycle A R damage income b k).1 := by
  rw [external,clamped_before R damage _ (Nat.le_refl k),replay_exact]
  funext x y
  simp [clamp]

/-- A one-round input clamp separates the traces exactly at rounds that
    generate at least one genuinely new link. -/
theorem distinguish_iff (k : Nat) :
    external R damage (clamp (replay A R damage income b) k) (k+1) ≠
      (cycle A R damage income b (k+1)).1 ↔
        ∃ x y, replay A R damage income b k x y := by
  rw [clamped_step,cycle]
  constructor
  · intro diff
    apply Classical.byContradiction
    intro no
    apply diff
    funext x y
    apply propext
    refine ⟨Or.inl,?_⟩
    rintro (e | ⟨p,r,a⟩)
    · exact e
    · exact Classical.byContradiction (fun miss => no ⟨x,y,p,r,a,miss⟩)
  · rintro ⟨x,y,p,r,a,miss⟩ eq
    exact miss ((congrFun (congrFun eq x) y).mpr (.inr ⟨p,r,a⟩))

/-- A missing edge may be invisible at block resolution. Require an
    actual lost internal path for a block-level separating experiment. -/
theorem distinguish_block {C : V → Prop} (n : Nat)
    (restored : Candidate (cycle A R damage income b (n+1)).1 C)
    {x y : V} (hx : C x) (hy : C y)
    (lost : ¬ Reach (damage n (cycle A R damage income b n).1) x y) :
    Candidate (external R damage (replay A R damage income b) (n+1)) C ∧
    ¬ Candidate (external R damage (clamp (replay A R damage income b) n) (n+1)) C := by
  rw [replay_exact,clamped_step]
  exact ⟨restored,fun h => lost (((recovery_iff restored).mp h).1 x y hx hy)⟩

end IncidenceCore.Becoming.Response
