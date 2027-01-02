module

public import NonLocalLib.Application.P5CompactResponse
public import NonLocalLib.Application.P5UnitProbe
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P5 · Unit mass on the shrinking interior

Mengesha and Du, §5, pp. 179–184. The entire scaled second moment
fits inside the collar. A direct lower bound avoids estimating a
fixed-domain Poincaré constant whose dependence on the collar is unknown.
The density may be singular and no radial monotonicity is needed here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open JumpSpace Probe

variable {g : ℝ → ℝ} {δ : ℝ}

/-- The rescaled leading kernel of §5. Values at zero are immaterial. -/
def leading (d : ℕ) (g : ℝ → ℝ) (δ r : ℝ) := rescale d g δ r / r ^ 2

theorem unit_moment [NeZero d] (hg : Density d g) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    Measurable (leading d g δ) ∧ (∀ r, 0 ≤ r → 0 ≤ leading d g δ r) ∧
    Integrable (fun z : V d => ‖z‖ ^ 2 * leading d g δ ‖z‖) volume ∧
    innerMoment d (leading d g δ) δ = 1 := by
  have hn := hg.rescaled hδ h₁
  have he : (fun z : V d => ‖z‖ ^ 2 * leading d g δ ‖z‖) =ᵐ[volume]
      (fun z => rescale d g δ ‖z‖) := by
    filter_upwards [volume.ae_ne (0 : V d)] with z hz
    rw [leading, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]
  refine ⟨hn.meas.div (measurable_id.pow_const _),
    fun r hr => div_nonneg (hn.pos _ hr) (sq_nonneg _), ?_, ?_⟩
  · apply Integrable.congr _ he.symm
    by_contra h
    exact one_ne_zero (hn.unit_mass.symm.trans (integral_undef h))
  rw [innerMoment_eq, ← integral_indicator measurableSet_ball, ← hn.unit_mass]
  apply integral_congr_ae
  have hs : ∀ᵐ z : V d ∂volume, z ∉ sphere (0 : V d) δ :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using volume.addHaar_sphere (0 : V d) δ)
  filter_upwards [hs, he] with z hz h
  by_cases hm : z ∈ ball (0 : V d) δ
  · rwa [indicator_of_mem hm]
  rw [indicator_of_notMem hm]
  simp only [mem_sphere, mem_ball, dist_zero_right] at hz hm
  have ht := lt_of_le_of_ne (le_of_not_gt hm) (Ne.symm hz)
  rw [rescale, hg.supp _ (by rwa [lt_div_iff₀ hδ, one_mul]), zero_div]

/-- A single constant for all horizons in (0,1]. -/
def uniformBound (d : ℕ) (Ω : Set (V d)) := (d : ℝ) * (diam Ω + 2) ^ 2

theorem uniform_poincare [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (z : admissible Ω (inset Ω δ) (leading d g δ)) :
    ‖disp Ω (inset Ω δ) (leading d g δ) z‖ ^ 2 ≤
      uniformBound d Ω * energy (leading d g δ) (disp Ω (inset Ω δ) (leading d g δ) z) := by
  obtain ⟨hm,hp,hi,hu⟩ := unit_moment hg hδ h₁
  obtain ⟨ho,hc,hd⟩ := inset_geometry Ω hδ
  have hs := subset_closure.trans hc
  have hr : ∀ x ∈ inset Ω δ, ∀ y ∈ inset Ω δ, ‖y-x‖ < diam Ω + 1 := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem hb (hs hy) (hs hx)).trans_lt (lt_add_one _)
  have hn : 0 ≤ diam Ω := diam_nonneg
  have he := (stays z).confined.lower hΩ.measurableSet ho.measurableSet hs
    (by positivity) hr hd hp hi.locallyIntegrable (energy_finite hm hp z.val)
  rw [hu,one_mul] at he
  refine he.trans ?_
  rw [uniformBound,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : diam Ω + 1 + δ ≤ diam Ω + 2) 2)
    (energy_nonneg hp _)) (by positivity)

#print axioms uniform_poincare

end NonLocalLib.Application.P5
