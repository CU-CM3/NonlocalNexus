module

public import NonLocalLib.Application.P5CenteredTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Rescaling after centering

The Jacobian cancels the volume normalization. The extra square in the leading profile comes from the centered quotient.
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

theorem signed_int (hF : Signed d F) (b : Bounds v M) (δ : ℝ) (x : V d) :
    Integrable (fun z => F ‖z‖ * center v x (δ • z)) := by
  apply (hF.integrable.abs.mul_const (4*M)).mono'
  · have h := hF.measurable
    have h' := b.smooth.continuous.measurable
    unfold center
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (b.value x)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (b.value (x + δ • z))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (b.value (x - δ • z))
  unfold center
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scaled_coeff (g F : ℝ → ℝ) (v : V d → ℝ) (t : ℝ) (e a x z : V d)
    (hδ : 0 < δ) :
    δ^d * (coeff (leading d g δ) (rescale d F δ) t a (δ • z) e * center v x (δ • z)) =
      angle e a z * (g ‖z‖ / ‖z‖^2 * difference v x δ z) +
        (t * ⟪e,a⟫) * (F ‖z‖ * center v x (δ • z)) := by
  unfold coeff angle leading rescale center difference
  simp only [norm_smul,Real.norm_of_nonneg hδ.le,real_inner_smul_right,
    mul_div_cancel_left₀ _ hδ.ne']
  by_cases hz : z = 0
  · subst z
    simp
    ring
  have h₀ := norm_pos_iff.mpr hz
  field_simp

theorem rescaled_row [NeZero d] (hg : Density d g) (hF : Signed d F) (b : Bounds v M)
    (t : ℝ) (e a x : V d) (hδ : 0 < δ) :
    (∫ z, coeff (leading d g δ) (rescale d F δ) t a z e * center v x z) =
      principal g v δ x e a + t * ⟪e,a⟫ * remainderF F v δ x := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hi : Integrable (fun z : V d => angle e a z * (g ‖z‖ / ‖z‖^2 * difference v x δ z)) := by
    apply ((angle_integrable e a (difference_integrable hg.normalized b hδ x)).div_const
      (d:ℝ)).congr
    filter_upwards with z
    simp only [Probe.weight]
    simp only [div_eq_mul_inv]
    calc
      _ = ((d:ℝ)*(d:ℝ)⁻¹) * (angle e a z * (g ‖z‖ * (‖z‖^2)⁻¹ * difference v x δ z)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd,one_mul]
  let H := fun z => coeff (leading d g δ) (rescale d F δ) t a z e * center v x z
  have hh : (∫ z, H z) = ∫ z, δ^d * H (δ • z) := by
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume H δ (hR:=hδ.le),
      finrank_euclideanSpace_fin,smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]
  rw [hh]
  simp only [H,scaled_coeff g F v t e a x _ hδ]
  rw [integral_add hi ((signed_int hF b δ x).const_mul _),integral_const_mul]
  rfl

#print axioms rescaled_row

end NonLocalLib.Application.P5.LocalLimit
