module

public import NonLocalLib.Application.H3ScaleSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The coefficient of the generator from a single Laplace value

Meerschaert and Scheffler, pp. 624, 633 and 636–637. The inverse clock
in the density, in the scaling limit and in the equation must be the
same clock. Equation (2.3) allows a free multiplicative normalization.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Resolvent

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Core NonLocalLib.Application.H3Fifth Kinetic
open Real Function ProbabilityTheory ShiftResolvent
open Clock IndependentLimits Jump Skorokhod

variable {Ω W E : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A : Ω → ℝ → E} {U : W → ℝ → ℝ} {μ : Measure E} {p : ℝ → E → ℝ}
    {g : ℝ → ℝ} {β : ℝ}

variable [SFinite μ] [μ.IsAddRightInvariant] [NullSingletonClass μ]

def logClock (g : ℝ → ℝ) (s : ℝ) :=
  -Real.log (∫ x in Ioi (0:ℝ), exp (-s*x) * g x)

-- claim: H3-t5-1@2
/-- One value at any positive argument recovers the generator coefficient.
No inverse-clock series is assumed. -/
theorem laplace_calibration (m : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : Law Q U β) (h : Free Q U)
    (hg : UnitDensity Q U g) (s : ℝ) (hs : 0 < s) :
    0 < logClock g s ∧
    ∀ k, Equation μ p (density g β p) β k ↔ k = s^β / logClock g s := by
  have he : logClock g s = clockScale Q U * s^β := by
    rw [logClock,hg.integral c hs.le,clock_laplace c (h Unit) hs,Real.log_exp,neg_mul,neg_neg]
  have hk := clock_scale_pos c
  have hx := Real.rpow_pos_of_pos hs β
  refine ⟨he.symm ▸ mul_pos hk hx,fun k => ?_⟩
  rw [(at_scale m d hd c h hg).2.1,he,mul_comm (clockScale Q U),← div_div,
    div_self hx.ne',one_div]

variable {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    [NormedSpace ℝ E] [SecondCountableTopology (E →L[ℝ] E)] {Y : ℕ → G → E}
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E}
    {J : ℕ → H → ℝ} {b : ℕ → ℝ} {q : ℝ → ℝ}

-- claim: H3-t5-1@2
/-- The same path limit has density (4.7) and satisfies the time-Laplace
weak form of (5.4) with a uniquely calibrated generator. Exactly one
positive rescaling of the waits' normalization gives unit coefficient. -/
theorem calibrated_kinetic (v : Attraction R P Y B K A) (hi : Free P A)
    (w : Attracted L Q J b U) (c : Law Q U β) (h : Free Q U)
    (hk : Tendsto (fun r => normal b (q r)*r) atTop (𝓝 1))
    (d : Densities μ p) (hd : Marginals P A μ p) (hg : UnitDensity Q U g) :
    Weak ClosedM (R.prod L) (trials B Y q J) atTop (P.prod Q) (Jump.motion A U) ∧
    Marginals (P.prod Q) (Jump.motion A U) μ (density g β p) ∧
    (∀ s > 0, 0 < logClock g s ∧
      ∀ k, Equation μ p (density g β p) β k ↔ k = s^β / logClock g s) ∧
    (Equation μ p (density g β p) β 1 ↔ clockScale Q U = 1) ∧
    ∃! a : ℝ, 0 < a ∧
      Weak ClosedM (R.prod L) (trials B Y (fun r => q (a*r)) J) atTop
        (P.prod Q) (Jump.motion A (adjust a U)) ∧
      Marginals (P.prod Q) (Jump.motion A (adjust a U)) μ (density (resized a g) β p) ∧
      Equation μ p (density (resized a g) β p) β 1 := by
  have hm := same_motion v hi
  obtain ⟨hmarg,_,hone,hscale⟩ := at_scale hm d hd c h hg
  have hw := (renewal_m1 v hi w c h hk).2.2.2.2.2.1
  refine ⟨hw,hmarg,laplace_calibration hm d hd c h hg,hone,?_⟩
  let a := ((clockScale Q U)⁻¹)^(β⁻¹)
  have ha : 0 < a := Real.rpow_pos_of_pos (inv_pos.mpr (clock_scale_pos c)) _
  obtain ⟨hweak,hmix,_⟩ := adjusted_solution v hi w c h hk d hd hg ha
  exact ⟨a,⟨ha,hweak,hmix,(hscale a ha).mpr rfl⟩,fun z h' => (hscale z h'.1).mp h'.2.2.2⟩

#print axioms laplace_calibration
#print axioms calibrated_kinetic

end NonLocalLib.Application.H3.Resolvent
