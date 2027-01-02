module

public import NonLocalLib.Application.E3WeakAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weak Harnack with a fixed outer buffer and the double-ball infimum. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E2.Buffered
open NonLocalLib.Application.E3.Lower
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

def weakBound (μ : Measure E) (p s t C : ℝ) (u : E → ℝ) (o : E) (R r : ℝ) : Prop :=
  IntegrableOn (fun x => |u x|^t) (ball o r) μ ∧
  powerMean μ t u o r ≤ C * essInf u (μ.restrict (ball o (2*r))) +
    C * (r/R)^(s*p/(p-1)) * tailSize μ p (s*p) (minus u) o R

-- claim: E2-t1-2@2
/-- Nonnegative measurable source, arbitrary outside sign. The infimum
stays on the double ball and the negative tail stays at the outer radius. -/
theorem buffered_harnack (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) (hl : s*p < dim E) (hL : 1 ≤ L)
    (ht : 0 < t) (ht' : t ≤ raised (dim E) p (s*p)) :
    p-1 < raised (dim E) p (s*p) ∧ raised (dim E) p (s*p) < dim E*(p-1)/(dim E-s*p) ∧
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R r : ℝ),
      Solution μ Ω p (dim E+s*p) L K f u → (∀ x, 0 ≤ f x) →
      ball o R ⊆ Ω → 0 < r → 4*r ≤ R → (∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x) →
      weakBound μ p s t C u o R r := by
  have hp' := zero_lt_one.trans hp
  have hσ := mul_pos hs.1 hp'
  obtain ⟨h₀,h₁⟩ := raised_range dim_pos hp hσ hl
  obtain ⟨C,hC,h⟩ := inner_mean μ hp hσ (mul_lt_of_lt_one_left hp' hs.2) hl hL ht ht'
  let M := (4:ℝ)^(s*p/(p-1))
  have hm : 0 < M := by unfold M; positivity
  refine ⟨h₀,h₁,C*(2+M),by positivity,?_⟩
  intro Ω K u f o R r hu hf hi hr hr' hn
  obtain ⟨hi',hj⟩ := h Ω K u f o R r hu hf hi hr hr' hn
  have hR : 0 < R := by linarith
  have he := lower_real u (by positivity : 0 < 2*r)
    (ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith : 2*r ≤ R)) le_rfl) hn)
  have h₂ := E2.Harnack.mass_nn μ p (s*p) u o hR hr
  refine ⟨hi',hj.trans ?_⟩
  rw [mul_assoc _ ((r/R)^(s*p/(p-1)))]
  change C * (2 * essInf u (μ.restrict (ball o (2*r))) +
    M * E2.Harnack.mass μ p (s*p) u o R r) ≤
      C*(2+M) * essInf u (μ.restrict (ball o (2*r))) + C*(2+M)*E2.Harnack.mass μ p (s*p) u o R r
  nlinarith [mul_nonneg (mul_pos hC hm).le he, mul_nonneg hC.le h₂]

#print axioms buffered_harnack

end NonLocalLib.Application.E2.Buffered
