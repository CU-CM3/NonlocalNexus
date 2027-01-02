module

public import NonLocalLib.Application.P5ProjectedTest
public import NonLocalLib.Application.P5SignedForm
import Mathlib.Tactic.Linarith

/-!
# P5 · The signed term in the local consistency test

For the signed radial kernel the zeroth absolute moment suffices.
After scaling, smooth compact tests yield a componentwise Navier limit
with the same normalization as the exact quadratic probe.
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

/-- Centered signed contribution after changing variables to z. -/
def remainderF (F : ℝ → ℝ) (v : Space d → ℝ) (h : ℝ) (x : Space d) :=
  ∫ z, F ‖z‖ * (2 * v x - v (x + h • z) - v (x - h • z))

theorem remainder_zero {F : ℝ → ℝ} (hF : Signed d F) (b : Bounds v M) (x : Space d) :
    Tendsto (fun h : ℝ => remainderF F v h x) (𝓝[>] 0) (𝓝 0) := by
  have hv := b.smooth.continuous
  have hp : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold remainderF
  conv_rhs => rw [show (0:ℝ) = ∫ _z : Space d, (0:ℝ) by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => |F ‖z‖| * (4 * M))
  · filter_upwards with h
    have hm := hF.measurable
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  · filter_upwards with h
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (b.value x)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (b.value (x + h • z))
    obtain ⟨h₅,h₆⟩ := abs_le.mp (b.value (x - h • z))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact hF.integrable.abs.mul_const _
  filter_upwards with z
  have hc : Continuous (fun h : ℝ =>
      F ‖z‖ * (2 * v x - v (x + h • z) - v (x - h • z))) := by fun_prop
  simpa only [Function.comp_def, zero_smul, add_zero, sub_zero, two_mul,add_sub_cancel_right,
    sub_self,mul_zero] using (hc.tendsto 0).comp hp

-- claim: P5-result-7@2
/-- Smooth component form of the consistency step preceding Theorem 5.4.
With unit radial mass the denominator is d(d+2). The signed term vanishes
for any fixed parameter. This tests the operator on smooth fields, not
the convergence of its inverses. -/
theorem smooth_component [NeZero d] (hg : Density d g) {F : ℝ → ℝ}
    (hF : Signed d F) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (x e a : Space d)
    (t : ℝ) :
    Tendsto (fun h : ℝ => principal g v h x e a + t * ⟪e,a⟫ * remainderF F v h x)
      (𝓝[>] 0) (𝓝 (-(navierEntry v x e a / ((d:ℝ) * ((d:ℝ) + 2))))) := by
  obtain ⟨C,b⟩ := bounds hv hk
  have hp : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let T := navierEntry v x e a / ((d:ℝ) * ((d:ℝ) + 2))
  have hs : Tendsto (fun h => principal g v h x e a + T) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun h => ‖e‖ * ‖a‖ * (C * h))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      rw [Real.norm_eq_abs]
      exact principal_rate hg b hh x e a
    simpa only [mul_zero] using (hp.const_mul C).const_mul (‖e‖ * ‖a‖)
  simpa only [add_sub_cancel_right,zero_sub,mul_zero,add_zero] using
    (hs.sub_const T).add ((remainder_zero hF b x).const_mul (t * ⟪e,a⟫))

#print axioms smooth_component

end NonLocalLib.Application.P5.Probe
