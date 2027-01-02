module

public import NonLocalLib.Application.G1SmallSignal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Pair the observation with its reflection about the signal. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1.Threshold
open ProbabilityTheory MeasureTheory Real Filter Topology Set
open scoped ENNReal NNReal Classical

variable {a u w x t m : ℝ} {D : ℝ → ℝ}

def clamp (t x : ℝ) := min t (max (-t) x)

theorem clamp_cutoff (ht : 0 ≤ t) (x : ℝ) : cutoff true t x = x-clamp t x := by
  unfold cutoff clamp
  simp only [ite_true]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,max_eq_right (by linarith)]
    split_ifs <;> grind
  rw [abs_of_nonpos hx]
  split_ifs <;> grind

theorem soft_pair (ht : 0 ≤ t) (x u : ℝ) :
    (cutoff true t x - u)^2 + (cutoff true t (2*u-x) - u)^2 ≤
      (2*t^2) + 2 * (x-u)^2 := by
  have hb (x : ℝ) : (clamp t x)^2 ≤ t^2 := by
    have h : |clamp t x| ≤ t :=
      abs_le.mpr ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hm : Monotone (clamp t) :=
    fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
  have hc : 0 ≤ (x-u) * (clamp t x-clamp t (2*u-x)) := by
    rcases le_total x u with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (hm (by linarith)))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm (by linarith)))
  rw [clamp_cutoff ht,clamp_cutoff ht]
  nlinarith [hb x,hb (2*u-x)]

theorem hard_pair (ht : 0 ≤ t) (hu : t < |u|) (x : ℝ) :
    (cutoff false t x - u)^2 + (cutoff false t (2*u-x) - u)^2 ≤
      t^2 + t + (2+t)*(x-u)^2 := by
  have hh : t ≤ |x| ∨ t ≤ |2*u-x| := by
    by_contra! h
    have h₁ := abs_lt.mp h.1
    have h₂ := abs_lt.mp h.2
    exact hu.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₃ (y : ℝ) (hy : |y| < t) :
      u^2 ≤ t^2+t+(1+t)*(y-u)^2 := by
    have ha : |u| ≤ t+|y-u| := by
      have h := abs_sub_abs_le_abs_sub u y
      rw [abs_sub_comm u y] at h
      linarith
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hb
    have hc := mul_nonneg ht (sq_nonneg (|y-u|-1))
    rw [sub_sq,sq_abs] at hc
    rw [add_sq,sq_abs] at hb
    linarith
  simp only [cutoff,Bool.false_eq_true,ite_false]
  split_ifs with h₁ h₂ h₂
  · nlinarith [mul_nonneg ht (sq_nonneg (x-u))]
  · nlinarith [h₃ _ (lt_of_not_ge h₂)]
  · nlinarith [h₃ _ (lt_of_not_ge h₁)]
  · tauto

#print axioms soft_pair
#print axioms hard_pair

end NonLocalLib.Application.G1.Threshold
