module

public import NonLocalLib.Application.P5HessianTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# P5 · Error estimate for the leading component on smooth tests

Centered differences of a scalar test times a fixed vector a, observed
along e. The kernel g has total integral one. In the scaled variable
the two powers of the horizon belong to the difference quotient.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Probe

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Directional Isotropic Laplacian Module
open scoped ContDiff

variable {d : ℕ} {g : ℝ → ℝ} {v : Space d → ℝ} {M h : ℝ}

open Horizon

theorem angle_bound (e a z : Space d) : |angle e a z| ≤ ‖e‖ * ‖a‖ := by
  by_cases hz : z = 0
  · simp only [hz,angle,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero,abs_zero]
    positivity
  have hp := norm_pos_iff.mpr hz
  rw [angle,abs_div,abs_of_nonneg (sq_nonneg ‖z‖),abs_mul,div_le_iff₀ (by positivity)]
  exact (mul_le_mul (abs_real_inner_le_norm e z) (abs_real_inner_le_norm a z)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem angle_integrable (e a : Space d) {f : Space d → ℝ} (hf : Integrable f) :
    Integrable (fun z => angle e a z * f z) := by
  apply (hf.norm.const_mul (‖e‖ * ‖a‖)).mono'
  · have hm : Measurable (angle e a) := by unfold angle; fun_prop
    exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs (angle _ _ _)]
  exact mul_le_mul_of_nonneg_right (angle_bound _ _ _) (norm_nonneg _)

/-- Symmetrized negative leading operator on a single vector component. -/
def principal (g : ℝ → ℝ) (v : Space d → ℝ) (h : ℝ) (x e a : Space d) :=
  ∫ z, angle e a z * (g ‖z‖ / ‖z‖ ^ 2 * difference v x h z)

theorem principal_rate [NeZero d] (hg : Density d g) (b : Bounds v M)
    (hh : 0 < h) (x e a : Space d) :
    |principal g v h x e a + navierEntry v x e a / ((d:ℝ) * ((d:ℝ) + 2))| ≤
      (‖e‖ * ‖a‖) * (M * h) := by
  have p := hg.normalized
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let k := weight d g
  have eh : (d:ℝ) * principal g v h x e a =
      ∫ z, angle e a z * (k ‖z‖ * difference v x h z) := by
    rw [principal,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp [k,weight]; ring)
  have eq : (d:ℝ) * (navierEntry v x e a / ((d:ℝ)*((d:ℝ)+2))) =
      ∫ z, angle e a z * (k ‖z‖ * quad v x z) := by
    rw [← trace_entry p]
    unfold k
    field_simp
  apply le_of_mul_le_mul_right _ hd
  rw [mul_comm _ (d:ℝ)]
  nth_rw 1 [← abs_of_pos hd]
  rw [← abs_mul, mul_add, eh, eq,
    ← integral_add (angle_integrable e a (difference_integrable p b hh x))
      (angle_integrable e a (hessian_integrable p b x))]
  have hn : (∫ z : Space d, k ‖z‖ * ‖z‖ ^ 2) ≤ (d:ℝ) := by
    simpa only [finrank_euclideanSpace_fin] using p.normalized.le
  refine Consistency.integral_bound
    (mul_nonneg (by positivity) (mul_nonneg b.nonneg hh.le)) p.finite hn ?_
  filter_upwards with z
  rw [← mul_add,abs_mul, mul_assoc (‖e‖ * ‖a‖)]
  exact mul_le_mul (angle_bound _ _ _) (weighted p b hh x z) (abs_nonneg _) (by positivity)

#print axioms principal_rate

end NonLocalLib.Application.P5.Probe
