module

public import NonLocalLib.Application.P1Cut
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P1 · Depth of the family of bonds crossing a material plane

Equations (39)–(41), Silling (2000), p. 185. Material points on
the negative ray and on the positive side must both belong to the
body. The depth set retains those restrictions, including the endpoints.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P1

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

open Function

/-- Depths at which a given reference bond crosses the plane in the body. -/
def depths (Ω : Set E) (n : E →L[ℝ] ℝ) (ν x z : E) :=
  {s : ℝ | s ∈ Icc 0 (n z) ∧ x - s • ν ∈ Ω ∧ x - s • ν + z ∈ Ω}

/-- Force per unit reference area in the original endpoint coordinates. -/
def ray (Ω : Set E) (n : E →L[ℝ] ℝ) (ν x : E) (F : E → E) (s : ℝ) (y : E) : E :=
  if 0 ≤ s ∧ x - s • ν ∈ Ω ∧ y ∈ Ω ∧ 0 ≤ n (y - x) then F (y - (x - s • ν)) else 0

def sweep (Ω : Set E) (n : E →L[ℝ] ℝ) (ν x : E) (F : E → E) (z : E) (s : ℝ) :=
  (depths Ω n ν x z).indicator (fun _ => F z) s

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem measurable_depths (Ω : Set E) (hΩ : MeasurableSet Ω)
    (n : E →L[ℝ] ℝ) (ν x z : E) : MeasurableSet (depths Ω n ν x z) := by
  have hb : Continuous (fun s : ℝ => x - s • ν) := by fun_prop
  exact measurableSet_Icc.inter ((hb.measurable hΩ).inter
    ((hb.add continuous_const).measurable hΩ))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem ray_translate (Ω : Set E) (n : E →L[ℝ] ℝ) (ν x : E) (hn : n ν = 1)
    (F : E → E) (s : ℝ) (z : E) :
    ray Ω n ν x F s (x - s • ν + z) = sweep Ω n ν x F z s := by
  have he : x - s • ν + z - x = z - s • ν := by abel
  have h : 0 ≤ n (x - s • ν + z - x) ↔ s ≤ n z := by
    rw [he,map_sub,map_smul,hn,smul_eq_mul,mul_one,sub_nonneg]
  simp only [ray,sweep,indicator,depths,mem_ofPred_eq,mem_Icc,h,add_sub_cancel_left]
  simp [and_assoc,and_left_comm,and_comm]

omit [CompleteSpace E] in
theorem sweep_integrable (μ : Measure E) [SFinite μ]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (n : E →L[ℝ] ℝ) (ν x : E)
    (F : E → E) (hf : Measurable F) (hm : Integrable (fun z => max (n z) 0 * ‖F z‖) μ) :
    Integrable (uncurry (sweep Ω n ν x F)) (μ.prod volume) := by
  let S := {p : E × ℝ | p.2 ∈ depths Ω n ν x p.1}
  have hb : Continuous (fun p : E × ℝ => x - p.2 • ν) := by fun_prop
  have hs : MeasurableSet S :=
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (n.continuous.measurable.comp measurable_fst))).inter
      ((hb.measurable hΩ).inter ((hb.add continuous_fst).measurable hΩ))
  have mh : Measurable (uncurry (sweep Ω n ν x F)) :=
    (hf.comp measurable_fst).indicator hs
  apply (integrable_prod_iff mh.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    exact (integrable_indicator_iff (measurable_depths Ω hΩ n ν x z)).mpr
      ((integrableOn_const (C := F z) (μ := volume) (s := Icc (0 : ℝ) (n z))
        measure_Icc_lt_top.ne).mono_set (fun _ h => h.1))
  refine hm.mono' mh.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards with z
  have hD : depths Ω n ν x z ⊆ Icc 0 (n z) := fun _ h => h.1
  simp only [uncurry,sweep,norm_indicator_eq_indicator_norm,
    integral_indicator (measurable_depths Ω hΩ n ν x z), setIntegral_const,smul_eq_mul]
  rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [Real.volume_real_Icc, sub_zero] using
    (measureReal_mono (μ:=volume) hD (measure_Icc_lt_top.ne))

theorem ray_moment (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    (Ω : Set E) (hΩ : MeasurableSet Ω) (n : E →L[ℝ] ℝ) (ν x : E) (hn : n ν = 1)
    (F : E → E) (hf : Measurable F) (hm : Integrable (fun z => max (n z) 0 * ‖F z‖) μ) :
    Integrable (uncurry (sweep Ω n ν x F)) (μ.prod volume) ∧
      (∫ s : ℝ, ∫ y, ray Ω n ν x F s y ∂μ) =
        ∫ z, volume.real (depths Ω n ν x z) • F z ∂μ := by
  have hi := sweep_integrable μ Ω hΩ n ν x F hf hm
  refine ⟨hi,?_⟩
  have he (s : ℝ) : (∫ y, ray Ω n ν x F s y ∂μ) = ∫ z, sweep Ω n ν x F z s ∂μ := by
    rw [← integral_add_left_eq_self (μ:=μ) (ray Ω n ν x F s) (x - s • ν)]
    simp_rw [ray_translate Ω n ν x hn]
  simp_rw [he]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with z
  unfold sweep
  rw [integral_indicator (measurable_depths Ω hΩ n ν x z),setIntegral_const]

#print axioms ray_moment

end NonLocalLib.Application.P1
