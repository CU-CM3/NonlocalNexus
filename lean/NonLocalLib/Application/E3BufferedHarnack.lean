module

public import NonLocalLib.Application.E2BufferedHarnack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the power-kernel estimate after freezing the nonlinear equation. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal NNReal Classical BigOperators ContDiff
open NonLocalLib.Core E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff TestSplit
open E4.Bound hiding rad
open E1.Osc E3.Excess E3Signed E3Transfer
open E3.MeasureData E2.Harnack E2.Buffered

variable {p s σ t R r H L A : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {u f : E → ℝ} {o : E} {K : E → E → ℝ}

-- claim: E3-t7-1@2
/-- The original nonlinear law on smooth tests with nonnegative continuous
source implies the estimate after freezing at the solution. -/
theorem law_harnack (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : s*p < dim E) (hL : 1 ≤ L)
    (ht : 0 < t) (ht' : t ≤ raised (dim E) p (s*p)) :
    p-1 < raised (dim E) p (s*p) ∧ raised (dim E) p (s*p) < dim E*(p-1)/(dim E-s*p) ∧
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (Φ : ℝ → ℝ) (u f : E → ℝ)
      (o : E) (R r : ℝ), IsOpen Ω → E3.MeasureData.Law p (dim E+s*p) L K Φ →
      Space μ p (dim E+s*p) u → SmoothData μ Ω K Φ u f →
      Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ball o R ⊆ Ω → 0 < r → 4*r ≤ R → (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) →
      weakBound μ p s t C u o R r := by
  have hL' : 1 ≤ contrast L := by
    have hx := one_le_mul_of_one_le_of_one_le hL hL
    exact one_le_mul_of_one_le_of_one_le hx hx
  obtain ⟨h₀,h₁,C,hC,h⟩ := buffered_harnack μ hp hs hl hL' ht ht'
  refine ⟨h₀,h₁,C,hC,?_⟩
  intro Ω K Φ u f o R r hΩ hg hu he hf hc hn hi hr hr' hnn
  exact h Ω _ u _ o R r (frozen_equation (orders μ hp hs) hΩ hg hu he hf hc)
    (fun x => mul_nonneg (mul_self_nonneg _) (hn x)) hi hr hr' hnn

#print axioms law_harnack

end NonLocalLib.Application.E3.Lower
