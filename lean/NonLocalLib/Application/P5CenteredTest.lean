module

public import NonLocalLib.Application.P5TestRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The physical weak action of the centered operator

A second-order bound on the centered difference controls the singular term. Fubini therefore applies after centering the test, even for a nonintegrable leading profile.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.LocalLimit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment Horizon Isotropic NonLocalLib.Core.Directional
open scoped ContDiff
variable {d : ℕ} {Ω U : Set (V d)} {ρ g F : ℝ → ℝ} {δ D M t : ℝ}
    {f : V d → V d} {v : V d → ℝ} {a : V d} {u w : H Ω}

def row (ρ F : ℝ → ℝ) (t : ℝ) (a : V d) (v : V d → ℝ)
    (f : V d → V d) (p : V d × V d) :=
  coeff ρ F t a p.1 (f p.2) * center v p.2 p.1

theorem center_bound (b : Bounds v M) (x z : V d) (hz : ‖z‖ ≤ 1) :
    |center v x z| ≤ 2*M*‖z‖^2 := by
  have h := centered b.smooth b.third one_pos x z
  have h' := quad_bound v x z
  have h₁ := mul_le_mul_of_nonneg_right (b.second x) (sq_nonneg ‖z‖)
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hz (show 2 ≤ (3:ℕ) by decide)) b.nonneg
  simp only [difference,one_smul,one_pow,div_one,mul_one] at h
  unfold center
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp h').2],
    by linarith [(abs_le.mp h).2,(abs_le.mp h').1]⟩

theorem row_int (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hi : Integrable (fun z : V d => ‖z‖^2 * ρ ‖z‖))
    (hρ : ∀ r, 1 < r → ρ r = 0) (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0)
    (t : ℝ) (a : V d) (b : Bounds v M) (hfm : Measurable f) (hf : Integrable f) :
    Integrable (row ρ F t a v f) (volume.prod volume) := by
  have hi' := ((hi.add (hF.integrable.abs.const_mul |t|)).mul_const
    (‖a‖ * (2*M))).mul_prod hf.norm
  refine hi'.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have h₁ := hF.measurable
    have h₂ := b.smooth.continuous.measurable
    unfold row coeff angle center
    fun_prop
  filter_upwards with p
  rcases le_or_gt ‖p.1‖ 1 with h | h
  · rw [row,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul (coeff_bound _ _ _ _ _ _) (center_bound b p.2 p.1 h)
      (abs_nonneg _) (by positivity)).trans ?_
    simp only [Pi.add_apply,abs_of_nonneg (hp _ (norm_nonneg p.1))]
    have h₁ := pow_le_one₀ (norm_nonneg p.1) h (n:=2)
    have hM := b.nonneg
    have h₂ := mul_le_of_le_one_right
      (by positivity : 0 ≤ |t| * |F ‖p.1‖| * ‖a‖ * (2*M) * ‖f p.2‖) h₁
    linarith only [h₂]
  simp [row,coeff,hρ _ h,hs _ h]

theorem centered_test [IsFiniteMeasure (fieldMeasure Ω)] (hΩ : MeasurableSet Ω)
    (hw : Window Ω δ v) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hi : Integrable (fun z : V d => ‖z‖^2 * ρ ‖z‖))
    (hρ : ∀ r, δ < r → ρ r = 0) (hF : Signed d F) (hs : ∀ r, δ < r → F r = 0)
    (t : ℝ) (hf : Extends u f) (b : Bounds v M)
    (hu : Integrable (squareDensity ρ u) (both Ω))
    (he : Integrable (squareDensity ρ w) (both Ω))
    (hv : (w : V d → V d) =ᵐ[fieldMeasure Ω] fun x => v x • a) :
    paired ρ u w + t * negativeF F u w =
      ∫ x, ∫ z, coeff ρ F t a z (f x) * center v x z := by
  obtain ⟨hi',he'⟩ := edge_test hm hp hF t hu he hf.eq hv
  have h := row_int hm hp hi (fun r hr => hρ r (h₁.trans_lt hr)) hF
    (fun r hr => hs r (h₁.trans_lt hr)) t a b hf.meas (ext_l1 hΩ hf)
  rw [← he',weak_rows hΩ hw hδ hρ hs hf b hi']
  exact (integral_prod _ h).symm.trans (integral_prod_symm _ h)

#print axioms centered_test

end NonLocalLib.Application.P5.LocalLimit
