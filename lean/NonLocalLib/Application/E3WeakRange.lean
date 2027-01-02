module

public import NonLocalLib.Application.E3LowerLocalMass
public import NonLocalLib.Application.E3LowerFrozen
public import NonLocalLib.Application.E2HarnackRescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative range of weak Harnack exponents above p minus one. -/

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

def raised (N p σ : ℝ) := (1+power N p σ)*(p-1)

theorem raised_range {N : ℝ} (hN : 0 < N) (hp : 1 < p) (hs : 0 < σ) (hl : σ < N) :
    p-1 < raised N p σ ∧ raised N p σ < N*(p-1)/(N-σ) := by
  have hb := (power_range hN hp hs hl).1
  have hp' := sub_pos.mpr hp
  have hn := sub_pos.mpr hl
  have h₁ : power N p σ < σ/(N-σ) := by
    rw [power,div_lt_div_iff₀ (by positivity) hn]
    have hh : (p-1)*(N-σ) < N*p := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hh hs]
  unfold raised
  refine ⟨by nlinarith,?_⟩
  calc
    _ < (1+σ/(N-σ))*(p-1) := by nlinarith
    _ = _ := by field_simp; ring

theorem raised_unit (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p) (hs : 0 < σ)
    (hs' : σ < p) (hl : σ < dim E) (hL : 1 ≤ L) :
    ∃ C > (0:ℝ), ∀ (Ω : Set E) (K : E → E → ℝ) (u f : E → ℝ) (o : E) (R : ℝ),
      Normal μ Ω p σ L K f u o R →
      (¬ ∀ᵐ x ∂μ.restrict (ball o (R/2)), 1/2 ≤ u x) →
      Lift μ u o R (R/2) (raised (dim E) p σ) C := by
  obtain ⟨A,hA,h₀⟩ := low_moment μ hp hs hs' L
  let M := startCost μ p A
  let β := power (dim E) p σ
  let D := spread (unitVol μ) p M
  have hV := unit_pos μ
  have hM : 0 < M := by unfold M startCost; positivity
  have hD := spread_pos hV p hM
  have hb := (power_range dim_pos hp hs hl).1
  have h₁ := zero_lt_one.trans_le hL
  have h₂ : 0 < extra μ p σ L M β D :=
    add_pos (mul_pos hV (threshold_pos _ _ hD))
      (mul_pos (slopeCost_pos _ _ _ hV hb hD) (allowance_pos μ hp hb h₁ hM σ))
  refine ⟨_,h₂,?_⟩
  intro Ω K u f o R h ht
  exact raise_moment hp hs hs' hl h (initial_moment hp h h₀ ht) hM (D:=D) rfl (β:=β) rfl

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem raised_integral (hu : Solution μ Ω p (dim E+σ) L K f u)
    (hR : 0 < R) (hr' : r ≤ R/2)
    (hH : 0 < H) (ht : 0 < t) (ht' : t ≤ raised (dim E) p σ)
    (hn : ∀ᵐ x ∂μ.restrict (ball o R), 0 ≤ u x)
    (h : Lift μ (fun x => u x/H) o R (R/2) (raised (dim E) p σ) A) :
    IntegrableOn (fun x => |u x|^t) (ball o r) μ ∧
    (∫ x in ball o r, |u x|^t ∂μ) ≤ H^t * (R^(dim E)*A) := by
  let F := fun x => level (u x/H)^(raised (dim E) p σ)
  have hh : IntegrableOn F (ball o r) μ := h.1.mono_set (ball_subset_ball hr')
  have hv : ∀ᵐ x ∂μ.restrict (ball o r), |u x|^t ≤ H^t * F x := by
    have hx : ball o r ⊆ ball o R := ball_subset_ball (by linarith)
    filter_upwards [ae_mono (Measure.restrict_mono hx le_rfl) hn] with x hx'
    have hp := div_nonneg hx' hH.le
    have hl : 1 ≤ level (u x/H) := by unfold level; simp [hp]
    have h₁ : u x/H ≤ level (u x/H) := by unfold level; rw [max_eq_left hp]; linarith
    have h₂ := (rpow_le_rpow hp h₁ ht.le).trans (rpow_le_rpow_of_exponent_le hl ht')
    rw [div_rpow hx' hH.le,div_le_iff₀' (by positivity)] at h₂
    rw [abs_of_nonneg hx']
    exact h₂
  have hm := hu.measurable
  have h₀ : IntegrableOn (fun x => |u x|^t) (ball o r) μ :=
    (hh.const_mul (H^t)).mono_nonneg (by apply Measurable.aestronglyMeasurable; fun_prop)
      (Eventually.of_forall fun x => by positivity) hv
  refine ⟨h₀,(integral_mono_ae h₀ (hh.const_mul _) hv).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (setIntegral_mono_set h.1
    (Eventually.of_forall fun _ => rpow_nonneg (level_pos _).le _)
    (Eventually.of_forall fun _ h' => ball_subset_ball hr' h')).trans h.2

#print axioms raised_range
#print axioms raised_integral

end NonLocalLib.Application.E3.Lower
