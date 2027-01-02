module

public import NonLocalLib.Application.P5FirstDerivatives
public import NonLocalLib.Application.P5ConsistencyRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · A weak test against a single vector component

Symmetrize the finite signed contribution by exchanging the endpoints.
The leading part is kept in paired form, so no first moment is used.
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

def coeff (ρ F : ℝ → ℝ) (t : ℝ) (a z e : V d) :=
  ρ ‖z‖ * angle e a z + t * F ‖z‖ * ⟪e,a⟫

def edgeTest (ρ F : ℝ → ℝ) (t : ℝ) (a : V d) (v : V d → ℝ)
    (f : V d → V d) (p : V d × V d) :=
  (coeff ρ F t a (p.2-p.1) (f p.1) - coeff ρ F t a (p.2-p.1) (f p.2)) *
  (v p.1 - v p.2)

def raw (ρ : ℝ → ℝ) (u w : H Ω) (p : V d × V d) :=
  ρ ‖p.2-p.1‖ * ⟪u p.1 - u p.2,projection p⟫ * ⟪w p.1 - w p.2,projection p⟫

theorem angle_axis (z e a : V d) : angle e a z = ⟪e,axis (-z)⟫ * ⟪a,axis (-z)⟫ := by
  rw [angle,axis,norm_neg,real_inner_smul_right,real_inner_smul_right,inner_neg_right,
    inner_neg_right,div_eq_mul_inv,← inv_pow]
  ring

theorem raw_int (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hu : Integrable (squareDensity ρ u) (both Ω))
    (hw : Integrable (squareDensity ρ w) (both Ω)) :
    Integrable (raw ρ u w) (both Ω) := by
  refine (hu.add hw).mono' ?_ ?_
  · have h := (Lp.stronglyMeasurable u).measurable
    have h' := (Lp.stronglyMeasurable w).measurable
    have k := (projection_measurable (d:=d)).measurable
    exact (((hm.comp (measurable_snd.sub measurable_fst).norm).mul
      (((h.comp measurable_fst).sub (h.comp measurable_snd)).inner k)).mul
      (((h'.comp measurable_fst).sub (h'.comp measurable_snd)).inner k)).aestronglyMeasurable
  filter_upwards with p
  have h₀ := hp _ (norm_nonneg (p.2-p.1))
  simp only [raw,squareDensity,Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg h₀]
  have h : ∀ a b : ℝ, |a| * |b| ≤ a^2+b^2 := by
    intro a b
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ _) h₀

theorem edge_test (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hF : Signed d F) (t : ℝ)
    (hu : Integrable (squareDensity ρ u) (both Ω))
    (hw : Integrable (squareDensity ρ w) (both Ω))
    (hf : f =ᵐ[fieldMeasure Ω] u)
    (hv : (w : V d → V d) =ᵐ[fieldMeasure Ω] fun x => v x • a) :
    Integrable (edgeTest ρ F t a v f) (both Ω) ∧
    (∫ p, edgeTest ρ F t a v f p ∂both Ω) = paired ρ u w + t * negativeF F u w := by
  have hi := raw_int hm hp hu hw
  have hj := hF.integrable_pair u w
  have hk : Integrable (fun p => perturbation F u w p.swap) (both Ω) := hj.swap
  have he : edgeTest ρ F t a v f =ᵐ[both Ω] fun p => raw ρ u w p -
      t * (perturbation F u w p + perturbation F u w p.swap) := by
    filter_upwards [endpoints hf,endpoints hv] with p h h'
    have ha : axis (-(p.2 - p.1)) = projection p := by rw [neg_sub,projection]
    simp only [edgeTest,coeff,angle_axis,ha,h.1,h.2,raw,perturbation,Prod.fst_swap,
      Prod.snd_swap,h'.1,h'.2,norm_sub_rev p.1 p.2,inner_sub_left,inner_sub_right,
      real_inner_smul_right,real_inner_smul_left]
    ring
  refine ⟨(hi.sub ((hj.add hk).const_mul t)).congr he.symm,?_⟩
  have hsum : Integrable (fun p => perturbation F u w p + perturbation F u w p.swap)
      (both Ω) := hj.add hk
  rw [integral_congr_ae he,integral_sub hi (hsum.const_mul t),integral_const_mul,
    integral_add hj hk,negativeF]
  unfold both at hi ⊢
  rw [integral_prod_swap,integral_prod (raw ρ u w) hi]
  unfold paired raw
  ring

#print axioms edge_test

end NonLocalLib.Application.P5.LocalLimit
