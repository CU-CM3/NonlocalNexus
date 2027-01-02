module

public import NonLocalLib.Application.P5TestPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Centering the weak test without a first moment

Once the weak integral is known to be integrable, shear the
two endpoints into a base point and a shift. For each fixed shift,
translate the terms involving the second endpoint before any integration
in the shift.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.LocalLimit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment Horizon Isotropic NonLocalLib.Core.Directional
open scoped ContDiff
variable {d : ℕ} {Ω U : Set (V d)} {ρ g F : ℝ → ℝ} {δ D M t : ℝ}
    {f : V d → V d} {v : V d → ℝ} {a : V d} {u w : H Ω}

variable {k : V d → ℝ}
def center (v : V d → ℝ) (x z : V d) := 2*v x - v (x+z) - v (x-z)

theorem integrate_row (hi : Integrable k) (b : Bounds v M) (z : V d) :
    (∫ x, (k x - k (x+z)) * (v x - v (x+z))) =
      ∫ x, k x * center v x z := by
  have h (w : V d) : Integrable (fun x => k x * v (x+w)) := by
    apply (hi.norm.mul_const M).mono'
    · exact hi.1.mul ((b.smooth.continuous.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable)
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs (v _)]
    exact mul_le_mul_of_nonneg_left (b.value _) (norm_nonneg _)
  let j := fun x => k x * (v x - v (x+z))
  let l := fun x => k x * (v x - v (x-z))
  have hv := h 0
  simp only [add_zero] at hv
  have hj : Integrable j := by simpa only [j,mul_sub] using hv.sub' (h z)
  have hl : Integrable l := by simpa only [l,mul_sub,← sub_eq_add_neg] using hv.sub' (h (-z))
  calc
    _ = ∫ x, j x + l (x+z) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [j,l]
      rw [add_sub_cancel_right]
      ring
    _ = ∫ x, j x + l x := by
      rw [integral_add hj (hl.comp_add_right z),integral_add_right_eq_self,integral_add hj hl]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [j,l,center]
      ring

theorem ext_l1 [IsFiniteMeasure (fieldMeasure Ω)] (hΩ : MeasurableSet Ω)
    (hf : Extends u f) : Integrable f := by
  have he : f = Ω.indicator f := by
    funext x
    by_cases h : x ∈ Ω <;> simp [h,hf.out]
  have hi : Integrable f (fieldMeasure Ω) :=
    ((Lp.memLp u).integrable (by norm_num)).congr hf.eq.symm
  rw [he]
  exact (integrable_indicator_iff hΩ).mpr hi

theorem coeff_bound (ρ F : ℝ → ℝ) (t : ℝ) (a z e : V d) :
    |coeff ρ F t a z e| ≤ (|ρ ‖z‖| + |t| * |F ‖z‖|) * ‖a‖ * ‖e‖ := by
  rw [coeff]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (angle_bound _ _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))).trans_eq ?_
  ring

theorem coeff_int (ρ F : ℝ → ℝ) (t : ℝ) (a z : V d) (hm : Measurable f) (hi : Integrable f) :
    Integrable (fun x => coeff ρ F t a z (f x)) := by
  refine (hi.norm.const_mul ((|ρ ‖z‖| + |t| * |F ‖z‖|) * ‖a‖)).mono' ?_ ?_
  · unfold coeff angle
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact coeff_bound _ _ _ _ _ _

def Window (Ω : Set (V d)) (δ : ℝ) (v : V d → ℝ) :=
  ∀ x, v x ≠ 0 → ∀ y, ‖y-x‖ ≤ δ → y ∈ Ω

theorem restrict_edges (hw : Window Ω δ v) (hδ : 0 < δ)
    (hρ : ∀ r, δ < r → ρ r = 0) (hF : ∀ r, δ < r → F r = 0)
    (t : ℝ) (a : V d) (f : V d → V d) :
    edgeTest ρ F t a v f = (Ω ×ˢ Ω).indicator (edgeTest ρ F t a v f) := by
  funext p
  by_cases hp : p ∈ Ω ×ˢ Ω
  · rw [indicator_of_mem hp]
  rw [indicator_of_notMem hp,edgeTest]
  rcases le_or_gt ‖p.2-p.1‖ δ with h | h
  · have h₁ : v p.1 = 0 := by
      by_contra h'
      exact hp ⟨hw _ h' _ (by simpa using hδ.le),hw _ h' _ h⟩
    have h₂ : v p.2 = 0 := by
      by_contra h'
      exact hp ⟨hw _ h' _ (by rwa [norm_sub_rev]),hw _ h' _ (by simpa using hδ.le)⟩
    rw [h₁,h₂,sub_zero,mul_zero]
  simp [coeff,hρ _ h,hF _ h]

theorem weak_rows [IsFiniteMeasure (fieldMeasure Ω)] (hΩ : MeasurableSet Ω)
    (hw : Window Ω δ v) (hδ : 0 < δ)
    (hρ : ∀ r, δ < r → ρ r = 0) (hF : ∀ r, δ < r → F r = 0)
    (hf : Extends u f) (b : Bounds v M)
    (hi : Integrable (edgeTest ρ F t a v f) (both Ω)) :
    (∫ p, edgeTest ρ F t a v f p ∂both Ω) =
      ∫ z, ∫ x, coeff ρ F t a z (f x) * center v x z := by
  let A := edgeTest ρ F t a v f
  have he := restrict_edges hw hδ hρ hF t a f
  have hd := hΩ.prod hΩ
  unfold both fieldMeasure at hi ⊢
  rw [Measure.prod_restrict] at hi ⊢
  have hi' := (integrable_indicator_iff hd).mpr hi
  rw [← he] at hi'
  rw [← integral_indicator hd,← he]
  have hm := measurePreserving_prod_add_swap (volume : Measure (V d)) volume
  have ha : AEStronglyMeasurable A
      ((volume.prod volume).map (fun p => (p.2,p.2+p.1))) := by
    rw [hm.map_eq]
    exact hi'.1
  have h : (∫ p, A p ∂volume.prod volume) =
      ∫ p, (A ∘ (fun q => (q.2,q.2+q.1))) p ∂volume.prod volume := by
    simpa only [hm.map_eq,Function.comp_apply] using integral_map hm.measurable.aemeasurable ha
  rw [h,integral_prod _ (hm.integrable_comp_of_integrable hi')]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Function.comp_apply,edgeTest,add_sub_cancel_left]
  exact integrate_row (coeff_int ρ F t a z hf.meas (ext_l1 hΩ hf)) b z

#print axioms weak_rows

end NonLocalLib.Application.P5.LocalLimit
