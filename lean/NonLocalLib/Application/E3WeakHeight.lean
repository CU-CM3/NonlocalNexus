module

public import NonLocalLib.Application.E3WeakRange
public import NonLocalLib.Application.E3LowerNegative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The essential infimum on the double ball, with the full exterior tail. -/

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

omit [Nontrivial E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lower_real (u : E → ℝ) (hr : 0 < r)
    (hc : ∀ᵐ x ∂μ.restrict (ball o r), H ≤ u x) :
    H ≤ essInf u (μ.restrict (ball o r)) := by
  let ν := μ.restrict (ball o r)
  have hm : NeZero ν := by
    have hh : 0 < ν univ := by
      unfold ν
      rw [Measure.restrict_apply_univ]
      exact measure_ball_pos μ o hr
    exact ⟨fun e => by simp [e] at hh⟩
  have h₀ : ∃ n : ℕ, ¬ ∀ᵐ x ∂ν, (n:ℝ) ≤ u x := by
    by_contra! hh
    obtain ⟨x,hx⟩ := (ae_all_iff.mpr hh).exists
    obtain ⟨n,hn⟩ := exists_nat_gt (u x)
    exact hn.not_ge (hx n)
  obtain ⟨n,hn⟩ := h₀
  refine le_essInf_of_ae_le H hc ?_
  refine ⟨(n:ℝ),?_⟩
  intro b hb
  by_contra! h
  apply hn
  change ∀ᵐ x ∂ν, b ≤ u x at hb
  exact hb.mono fun _ hx => h.le.trans hx

def startHeight (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (R r : ℝ) :=
  2 * essInf u (μ.restrict (ball o (2*r))) +
    4^(σ/(p-1)) * E2.Harnack.mass μ p σ u o R r

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem sufficient_height (hp : 1 < p) (hr : 0 < r) (hr' : 4*r ≤ R)
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (h : startHeight μ p σ u o R r < H) :
    0 < H ∧ (4*r)^σ * outside μ p σ (minus u) o (4*r) ≤ H^(p-1) ∧
    (¬ ∀ᵐ x ∂μ.restrict (ball o (4*r/2)), H/2 ≤ u x) := by
  have hR : 0 < R := by linarith
  have h₁ := lower_real u (by positivity : 0 < 2*r)
    (ae_mono (Measure.restrict_mono (ball_subset_ball (by linarith : 2*r ≤ R)) le_rfl) hn)
  have h₂ := E2.Harnack.mass_nn μ p σ u o hR hr
  have hp' := sub_pos.mpr hp
  have h₃ : 0 ≤ (4:ℝ)^(σ/(p-1)) * E2.Harnack.mass μ p σ u o R r := by positivity
  unfold startHeight at h
  refine ⟨by linarith,?_,?_⟩
  · have he : ((4:ℝ)^(σ/(p-1)) * E2.Harnack.mass μ p σ u o R r)^(p-1) =
        (4*r)^σ * outside μ p σ (minus u) o (4*r) := by
      unfold E2.Harnack.mass
      rw [negative_fixed hp hr' hn,← mul_assoc,← mul_rpow (by norm_num) (by positivity),
        ← mul_div_assoc,mul_rpow (by positivity) (tail_nn _ _ _ _ _ hR),
        tail_power hp hR,← rpow_mul (by positivity),div_mul_cancel₀ _ hp'.ne',
        div_rpow (by positivity) hR.le]
      field_simp
    rw [← he]
    exact rpow_le_rpow h₃ (by linarith) hp'.le
  intro hh
  rw [show 4*r/2 = 2*r by ring] at hh
  linarith [lower_real u (by positivity : 0 < 2*r) hh]

#print axioms lower_real
#print axioms sufficient_height

end NonLocalLib.Application.E3.Lower
