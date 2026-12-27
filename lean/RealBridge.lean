import AffineCore
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Interpretation of the sparse-row interface over the real numbers. -/

namespace Erdos644

abbrev Vars := Nat → ℝ

def coord (x : Vars) (j : Nat) : ℝ := if j = 0 then 1 else x j

def eval (x : Vars) : Row → ℝ
  | [] => 0
  | (j, z) :: a => (z : ℝ) * coord x j + eval x a

theorem eval_insert (x : Vars) (j : Nat) (z : Int) (a : Row) :
    eval x (insertTerm j z a) = (z : ℝ) * coord x j + eval x a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨i,w⟩ := p
    rw [insertTerm]
    split
    · rfl
    split
    · next he =>
        subst i
        split
        · next hz =>
            have hw : w = -z := by rw [← neg_add_cancel_left z w, hz, add_zero]
            rw [eval, hw, Int.cast_neg]
            ring
        · rw [eval, eval, Int.cast_add]
          ring
    · rw [eval, ih, eval]
      ring

theorem eval_addScaled (x : Vars) (t : Int) (b a : Row) :
    eval x (addScaled t b a) = (t : ℝ) * eval x a + eval x b := by
  induction a with
  | nil => simp [eval, addScaled]
  | cons p a ih =>
    obtain ⟨j,z⟩ := p
    rw [addScaled, eval_insert, ih, eval, Int.cast_mul]
    ring

def weak (x : Vars) (a : Row) : Prop := 0 ≤ eval x a

theorem total_sound (x : Vars) (ts : List Term) (h : holds (weak x) ts) :
    0 ≤ eval x (total ts) ∧ (strict ts = true → 0 < eval x (total ts)) := by
  induction ts with
  | nil => simp [eval, total, strict]
  | cons t ts ih =>
    obtain ⟨a,p,n⟩ := t
    rw [holds] at h
    obtain ⟨h₁,h₂⟩ := h
    obtain ⟨hn,hs⟩ := ih h₂
    have hc : (0 : ℝ) < (n.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [total, eval_addScaled]
    cases p with
    | false =>
      change ¬ (0 ≤ eval x a) at h₁
      simp only [Term.coeff, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_natCast]
      have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos hc) (lt_of_not_ge h₁)
      exact ⟨(add_pos_of_pos_of_nonneg hp hn).le, fun _ => add_pos_of_pos_of_nonneg hp hn⟩
    | true =>
      change 0 ≤ eval x a at h₁
      simp only [Term.coeff, ite_true, Int.cast_natCast, strict, Bool.not_true, Bool.false_or]
      have hp := mul_nonneg hc.le h₁
      exact ⟨add_nonneg hp hn, fun h₃ => add_pos_of_nonneg_of_pos hp (hs h₃)⟩

theorem sound_real (x : Vars) (ts : List Term) (hz : total ts = [])
    (hs : strict ts = true) (h : holds (weak x) ts) : False := by
  have ht := (total_sound x ts h).2 hs
  rw [hz, eval] at ht
  exact lt_irrefl _ ht

theorem negOne_real (x : Vars) : ¬ (0 ≤ eval x negOne) := by
  simp [eval, coord, negOne]

def realPoint (x : Vars) : Point where
  test := weak x
  slack := negOne_real x
  sound := sound_real x

end Erdos644
