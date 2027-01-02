module

public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A geometric tail bound for arbitrary real powers away from the singularity. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.PowerTail
open Finset Filter Topology

def term (a x : ℝ) (i : ℕ) := (binomialSeries ℝ a).coeff i * x^i
def majorant (a r : ℝ) : ℝ := ∑' i : ℕ, |term a r i|

theorem power_sum (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (term a x) ((1+x)^a) := by
  have h : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs,
      ← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hx
  unfold term
  simpa [mul_comm] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=a)).hasSum_sub h

theorem majorant_nn (a r : ℝ) : 0 ≤ majorant a r := tsum_nonneg fun _ => abs_nonneg _

theorem uniform_tail (a : ℝ) {r q x : ℝ} (hr : 0 ≤ r) (hl : r < 1)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hx : |x| ≤ r*q) (m : ℕ) :
    |(1+x)^a - ∑ i ∈ range m, term a x i| ≤ majorant a r * q^m := by
  have h := power_sum a (hx.trans_lt ((mul_le_of_le_one_right hr hu).trans_lt hl))
  have hh := (power_sum a (show |r| < 1 by rwa [abs_of_nonneg hr])).summable.abs
  have ht := h.tendsto_sum_nat.comp (tendsto_add_atTop_nat m)
  apply le_of_tendsto (ht.sub (tendsto_const_nhds (x:=∑ i ∈ range m, term a x i))).abs
  filter_upwards with l
  change |(∑ i ∈ range (l+m), term a x i) - ∑ i ∈ range m, term a x i| ≤ _
  rw [← sum_Ico_eq_sub _ (Nat.le_add_left m l)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ Ico m (l+m), |term a r i| * q^m := by
      apply sum_le_sum
      intro i hi
      have hi' := (mem_Ico.mp hi).1
      rw [term,term,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hr,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (pow_le_pow_left₀ (abs_nonneg x) hx i).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hu hi') (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hh.sum_le_tsum _ (fun i _ => abs_nonneg _)) (by positivity)

#print axioms uniform_tail

end NonLocalLib.Core.PowerTail
