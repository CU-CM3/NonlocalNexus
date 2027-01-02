module

public import NonLocalLib.Application.E6LinearSigns
public import NonLocalLib.Application.E6OddEquation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The supercritical theorem with precise parameter topology and signed regularity range. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E6StepIteration E6StepRows E6SmoothingEuler
open NonLocalLib.Core ImplicitFlow ContractiveExtension
open E6Continue E6Continue.Spectral E6Conservation
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {f g : State E} {U V : ℝ≥0 → State E}
    {t : ℝ≥0}

-- claim: E6-t2-2@2
/-- Joint dependence uses the compact-open topology, with the full
time axis for perturbations of the data alone. The regularity clause
covers either sign and arbitrary data for the linear power. -/
theorem supercritical_estimates (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : mStar E σ < m) :
    Continuous (path E) ∧
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E, ∀ U, FourierWeak hσ m f U →
      U = ⇑(path E (⟨(m,σ),hσ,hm⟩,f)) ∧ FourierStrong hσ m f U ∧
      (∀ t, (∫ x, U t x) = ∫ x, f x) ∧
      (∀ (g : State E) V, FourierWeak hσ m g V →
        (∀ t, dist (U t) (V t) ≤ dist f g) ∧ ∀ s t, s ≤ t →
        ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (U s - V s)‖) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → ∀ s t, s ≤ t →
        eLpNorm (⇑(U t)) q volume ≤ eLpNorm (⇑(U s)) q volume) ∧
      (∀ p : ℝ, 1 ≤ p → 0 < rateC E m σ p ∧
        (Integrable (fun x => |f x|^p) → ∀ t > (0:ℝ≥0),
          eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal (envelope m σ p f t))) ∧
      (∀ t, 0 ≤ f → (U t = 0 ↔ f = 0)) ∧ Interior f U α ∧
      ((0 ≤ f ∨ f ≤ 0 ∨ m = 1) →
        ∃ u : ℝ≥0 → E → ℝ, OnStrips α u ∧ ∀ t > (0:ℝ≥0), u t =ᵐ[volume] U t) := by
  have h₀ : 0 < m := lt_of_le_of_lt (div_nonneg (le_max_right _ _) (by positivity)) hm
  obtain ⟨hc,α,hα,hr⟩ := theorem22_parts E hσ hm
  refine ⟨hc,α,hα,?_⟩
  intro f U hu
  obtain ⟨he,hv,hb,ho,hn,hs,hz,hi⟩ := hr _ _ hu
  refine ⟨he,hv,hb,fun g V hw => ⟨all_time_data h₀ hu hw,ho g V hw⟩,
    hn,hs,hz,hi,?_⟩
  have reg : ∀ f : State E, ∀ U, FourierWeak hσ m f U → Interior f U α :=
    fun f U h => (hr f U h).2.2.2.2.2.2.2
  rintro (hp | hn' | hlin)
  · obtain ⟨u,hw,_,hh⟩ := hi
    exact ⟨u,(hh hp).1,hw⟩
  · obtain ⟨u,hw,_,hh⟩ := reg _ _ (reflect_solution h₀ hu)
    refine ⟨fun t x => -u t x,?_,?_⟩
    · intro a ha
      obtain ⟨C,hC,hk⟩ := (hh (neg_nonneg.mpr hn')).1 a ha
      refine ⟨C,hC,?_⟩
      intro s t hs ht x y
      rw [dist_neg_neg]
      exact hk s t hs ht x y
    intro t ht
    filter_upwards [hw t ht,Lp.coeFn_neg (U t)] with x hx hy
    rw [hx,hy,Pi.neg_apply,neg_neg]
  subst m
  exact signed_linear_strips hm reg hu

#print axioms supercritical_estimates

end NonLocalLib.Application.E6Fifth
