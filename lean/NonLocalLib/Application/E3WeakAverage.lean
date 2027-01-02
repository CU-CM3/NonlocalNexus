module

public import NonLocalLib.Application.E3WeakHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unscaling the improved moment on the inner ball. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal NNReal Classical BigOperators ContDiff
open NonLocalLib.Core E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit
open E4.Bound hiding rad
open E1.Osc E3.Excess E3Signed E3Transfer
open E3.MeasureData E2.Harnack

variable {p s σ t R r H L A : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u f : E → ℝ} {o : E} {K : E → E → ℝ}

def powerMean (μ : Measure E) (t : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :=
  ((∫ x in ball o r, |u x|^t ∂μ) / μ.real (ball o r))^(t⁻¹)

theorem convert_mean (μ : Measure E) [μ.IsAddHaarMeasure] (o : E)
    (ht : 0 < t) (hr : 0 < r) (hH : 0 < H) (hA : 0 < A)
    (h : (∫ x in ball o r, |u x|^t ∂μ) ≤ H^t * ((4*r)^(dim E)*A)) :
    powerMean μ t u o r ≤ ((4:ℝ)^(dim E)*A/unitVol μ)^(t⁻¹) * H := by
  have hv := unit_pos μ
  let C := (4:ℝ)^(dim E)*A/unitVol μ
  have hc : 0 < C := by unfold C; positivity
  have hi : 0 ≤ (∫ x in ball o r, |u x|^t ∂μ) := integral_nonneg fun _ => by positivity
  have h₁ : (∫ x in ball o r, |u x|^t ∂μ) / μ.real (ball o r) ≤ C * H^t := by
    rw [volume_formula μ o hr,div_le_iff₀ (by positivity)]
    apply h.trans_eq
    rw [mul_rpow (by norm_num) hr.le]
    unfold C
    field_simp
  unfold powerMean
  refine (Real.rpow_le_rpow (div_nonneg hi measureReal_nonneg) h₁ (by positivity)).trans_eq ?_
  rw [mul_rpow hc.le (by positivity),Real.rpow_rpow_inv hH.le ht.ne']

-- claim: E3-t7-1@2
/-- The lift is uniform over positive right-hand sides. Removing the
strict threshold retains an essential infimum, including zero. -/
theorem inner_mean (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hl : σ < dim E) (hL : 1 ≤ L)
    (ht : 0 < t) (ht' : t ≤ raised (dim E) p σ) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R r : ℝ),
      Solution μ Ω p (dim E+σ) L K f u → (∀ x, 0 ≤ f x) →
      ball o R ⊆ Ω → 0 < r → 4*r ≤ R → (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) →
      IntegrableOn (fun x => |u x|^t) (ball o r) μ ∧
      powerMean μ t u o r ≤ C * startHeight μ p σ u o R r := by
  obtain ⟨A,hA,hc⟩ := raised_unit μ hp hs hs' hl hL
  have hv := unit_pos μ
  let C := ((4:ℝ)^(dim E)*A/unitVol μ)^(t⁻¹)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro Ω K u f o R r hu hf hi hr hr' hn
  let T := 4*r
  have hT : 0 < T := by unfold T; positivity
  have hsub : ball o T ⊆ ball o R := ball_subset_ball hr'
  have hn' : ∀ᵐ x ∂μ.restrict (ball o T), 0 ≤ u x := ae_mono (Measure.restrict_mono hsub le_rfl) hn
  let m := startHeight μ p σ u o R r
  have he (H : ℝ) (hH : m < H) :
      IntegrableOn (fun x => |u x|^t) (ball o r) μ ∧ powerMean μ t u o r ≤ C * H := by
    obtain ⟨hp₀,h₀,h₁⟩ := sufficient_height hp hr hr' hn hH
    let v := fun x => u x/H
    have hv' : minus v = fun x => minus u x/H := by
      funext x
      rw [minus,minus,clip,clip,← max_div_div_right hp₀.le,zero_div,neg_div]
    have h₂ : Normal μ Ω p σ L K (fun x => f x/H^(p-1)) v o T := by
      refine ⟨vertical hp₀ hu,hsub.trans hi,hT,hn'.mono (fun _ hx => div_nonneg hx hp₀.le),
        ?_,fun x => div_nonneg (hf x) (by positivity)⟩
      unfold E4.Bound.outside
      rw [hv',vertical_far hp₀,integral_div,← mul_div_assoc,
        div_le_iff₀ (by positivity),one_mul]
      exact h₀
    have h₃ : ¬ ∀ᵐ x ∂μ.restrict (ball o (T/2)), 1/2 ≤ v x := by
      intro h
      apply h₁
      filter_upwards [h] with x hx
      have h' := (le_div_iff₀ hp₀).mp hx
      linarith
    obtain ⟨h₄,h₅⟩ := raised_integral hu hT (by unfold T; linarith : r ≤ T/2)
      hp₀ ht ht' hn' (hc Ω K v _ o T h₂ h₃)
    exact ⟨h₄,convert_mean μ o ht hr hp₀ hA h₅⟩
  refine ⟨(he (m+1) (by linarith)).1,?_⟩
  apply ge_of_tendsto (show Tendsto (fun H => C*H) (𝓝[>] m) (𝓝 (C*m)) from
    (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)))
  filter_upwards [self_mem_nhdsWithin] with H hH
  exact (he H hH).2

#print axioms inner_mean

end NonLocalLib.Application.E3.Lower
