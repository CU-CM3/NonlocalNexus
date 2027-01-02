module

public import NonLocalLib.Application.P5SignedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Strong consistency for smooth vector components

Section 5. Quantify the signed part separately and control the combined
error in an arbitrary finite observation measure. This is a bound on a
fixed smooth test, not on a family of volume-constrained solutions.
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

variable {F : ℝ → ℝ}

theorem remainder_rate (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0)
    (b : Bounds v M) (hh : 0 < h) (h₁ : h ≤ 1) (x : Space d) :
    |remainderF F v h x| ≤ (2 * M * h ^ 2) * total d F := by
  rw [remainderF,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hF.integrable.abs.const_mul (2 * M * h ^ 2))
    ?_).trans_eq (integral_const_mul _ _)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,mul_comm (2 * M * h ^ 2)]
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have hM := b.nonneg
    have ht := (centered b.smooth b.third hh x z).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz))
    have hq := (quad_bound v x z).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (b.second _))
    have hd : |difference v x h z| ≤ 2 * M := by
      have hw := mul_le_of_le_one_right hM h₁
      exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1,(abs_le.mp hq).2],
        by linarith [(abs_le.mp ht).2,(abs_le.mp hq).1]⟩
    rw [difference,abs_div,abs_of_nonneg (sq_nonneg h),div_le_iff₀ (by positivity)] at hd
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  simp only [hs _ hz,abs_zero,zero_mul,le_refl]

def defect (g F : ℝ → ℝ) (v : Space d → ℝ) (t h : ℝ) (e a x : Space d) :=
  principal g v h x e a + t * ⟪e,a⟫ * remainderF F v h x +
    navierEntry v x e a / ((d:ℝ) * ((d:ℝ) + 2))

theorem defect_meas (hg : Density d g) (hF : Signed d F) (b : Bounds v M)
    (t h : ℝ) (e a : Space d) : Measurable (defect g F v t h e a) := by
  have hv := b.smooth.continuous
  have hm := hg.meas
  have hf := hF.measurable
  have h₁ : StronglyMeasurable (fun x => principal g v h x e a) := by
    unfold principal
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry angle difference
    fun_prop
  have h₂ : StronglyMeasurable (fun x => remainderF F v h x) := by
    unfold remainderF
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  have h₃ : Continuous (fun x => navierEntry v x e a) := by
    have hl := continuous_laplacian b
    have hd : Continuous (fderiv ℝ (fderiv ℝ v)) :=
      (b.smooth.fderiv_right (m:=2) (by norm_num)).continuous_fderiv (by norm_num)
    unfold navierEntry
    fun_prop
  exact (h₁.measurable.add (measurable_const.mul h₂.measurable)).add
    (h₃.measurable.div_const _)

-- claim: P5-result-7@2
/-- In any finite observation measure the scaled test error is in L² and
tends to zero there. The explicit pointwise estimate separates the
first-order Taylor error from the second-order signed contribution. -/
theorem test_l2 [NeZero d] (hg : Density d g) (hF : Signed d F)
    (hs : ∀ r, 1 < r → F r = 0) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (t : ℝ) (e a : Space d) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    (∃ M, 0 ≤ M ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      MemLp (defect g F v t h e a) 2 μ ∧
      ∀ x, |defect g F v t h e a x| ≤ ‖e‖ * ‖a‖ * (M * h) +
        |t * ⟪e,a⟫| * ((2 * M * h ^ 2) * total d F)) ∧
    Tendsto (fun h => lpNorm (defect g F v t h e a) 2 μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,b⟩ := bounds hv hk
  let err (h : ℝ) := ‖e‖ * ‖a‖ * (C * h) + |t * ⟪e,a⟫| * ((2 * C * h ^ 2) * total d F)
  have dom (h : ℝ) (hh : 0 < h) (h₁ : h ≤ 1) (x : Space d) :
      ‖defect g F v t h e a x‖ ≤ err h := by
    rw [Real.norm_eq_abs,defect,add_right_comm]
    refine (abs_add_le _ _).trans (add_le_add (principal_rate hg b hh x e a) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (remainder_rate hF hs b hh h₁ x) (abs_nonneg _)
  refine ⟨⟨C,b.nonneg,?_⟩,?_⟩
  · intro h hh h₁
    exact ⟨MemLp.of_bound (defect_meas hg hF b t h e a).aestronglyMeasurable _
      (Eventually.of_forall (dom h hh h₁)),fun x => by rw [← Real.norm_eq_abs]; exact dom h hh h₁ x⟩
  have hp : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun h => ‖err h‖ * μ.real univ ^ (2:ℝ≥0∞).toReal⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous err := by unfold err; fun_prop
    simpa [err] using (hc.norm.tendsto 0).comp hp |>.mul_const
      (μ.real univ ^ (2:ℝ≥0∞).toReal⁻¹)
  apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ he
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with h hh h₁
  apply (lpNorm_mono_real (memLp_const _) (dom h hh h₁.le)).trans_eq
  rw [lpNorm_const' (by norm_num) (by norm_num)]

#print axioms test_l2

end NonLocalLib.Application.P5.Probe
