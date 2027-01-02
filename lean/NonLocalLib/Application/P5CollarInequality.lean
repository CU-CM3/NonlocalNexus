module

public import NonLocalLib.Application.P5EnergyForm
import Mathlib.Tactic.Linarith

/-!
# P5 · The two weights in the Poincaré estimate

Mengesha and Du (2014), pp. 167–169. We keep the interior region fixed,
use the closure in (2.4), and distinguish the displayed second-moment
weight from the unmodified kernel defining the seminorm.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open JumpSpace

theorem diameter_comparison (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r) (u : H Ω)
    (he : Integrable (squareDensity ρ u) (both Ω)) :
    energy (hat ρ) u ≤ diam Ω ^ 2 * energy ρ u := by
  unfold energy
  rw [← integral_const_mul]
  refine integral_mono_ae (energy_hat_finite hΩ hb he) (he.const_mul _) ?_
  filter_upwards [endpoints (ae_restrict_mem (μ:=volume) hΩ.measurableSet)] with p h
  have hd : ‖p.2 - p.1‖ ≤ diam Ω := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hb h.2 h.1
  have hn : 0 ≤ squareDensity ρ u p :=
    mul_nonneg (hp _ (norm_nonneg _)) (sq_nonneg _)
  simpa only [squareDensity,hat,mul_assoc] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) hn

-- claim: P5-result-3@2
/-- Proposition 2.8 for a fixed interior. The same positive constant gives
both the bound with the second-moment weight and the diameter-scaled
estimate for the original energy. The constant may depend on the collar.
Positive radial mass is required in the sense of measure. -/
theorem collar_poincare (h : Region Ω U ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : admissible Ω U ρ,
      ‖disp Ω U ρ z‖ ^ 2 ≤ C * energy (hat ρ) (disp Ω U ρ z) ∧
      ‖disp Ω U ρ z‖ ≤ √C * diam Ω * √(energy ρ (disp Ω U ρ z)) := by
  obtain ⟨_,C,_,hc,hh⟩ := fixed_interior h.domain h.bounded h.measurable h.compact
    h.inside h.kernel h.nonneg h.moment h.mass
  refine ⟨C,hc,?_⟩
  intro z
  have h₁ : ‖disp Ω U ρ z‖ ^ 2 ≤ C * energy (hat ρ) (disp Ω U ρ z) :=
    (hh z.val (stays z)).2
  have h₂ := diameter_comparison h.domain h.bounded h.nonneg (disp Ω U ρ z)
    (energy_finite h.kernel h.nonneg z.val)
  refine ⟨h₁,?_⟩
  have h₃ := Real.sqrt_le_sqrt (h₁.trans (mul_le_mul_of_nonneg_left h₂ hc.le))
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hc.le,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq diam_nonneg,← mul_assoc] at h₃

#print axioms collar_poincare

end NonLocalLib.Application.P5
