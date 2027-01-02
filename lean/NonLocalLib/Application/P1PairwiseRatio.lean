module

public import NonLocalLib.Application.P1TractionSymmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P1 · The quarter ratio from two homogeneous tests

Silling (2000), §11, pp. 194–195. Work with stress increments from
the unstressed reference. Test the measured Lamé law on two rank-one
gradients across the same material plane.
The symmetry of the integrands forces the Cauchy relation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P1

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

/-- Classical isotropic traction of the displacement gradient
t p ⊗ q on the plane with normal e. -/
def lameTraction (l m t : ℝ) (e q p : Body) :=
  (t * l * ⟪p,q⟫) • e + (t * m * ⟪q,e⟫) • p + (t * m * ⟪p,e⟫) • q

/-- The measured incremental traction is obtained from the bond law
using (41). Isotropy here refers to the classical stress response on
rank-one gradients, not to a prescribed relation between its moduli. -/
def IsotropicCut (Ω : Set Body) (x e : Body) (k c : ℝ → ℝ) (l m t : ℝ) :=
  ∀ q p : Body, ‖q‖ = 1 → ‖p‖ = 1 →
    InteriorLoad Ω x e (increment (linearBond k c) t q p) ∧
    normalTraction Ω x e (increment (linearBond k c) t q p) = lameTraction l m t e q p

-- claim: P1-result-4@2
/-- Equations (94)–(95). In the original three-dimensional pairwise
model the tractions of two independent homogeneous deformations force
the two Lamé moduli to coincide. The ratio is one quarter. The
generalized force functional of §15 is outside these hypotheses. -/
theorem pairwise_ratio {Ω : Set Body} (hΩ : MeasurableSet Ω) {x e a : Body}
    (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hea : ⟪e,a⟫ = 0)
    {k c : ℝ → ℝ} {l m t : ℝ} (ht : t ≠ 0) (hm : 0 < m)
    (iso : IsotropicCut Ω x e k c l m t) :
    l = m ∧ l / (2 * (l + m)) = 1/4 ∧
      ⟪e,normalTraction Ω x e (increment (linearBond k c) t e e)⟫ = t * (3 * m) ∧
      m * (3*l+2*m) / (l+m) = 5*m/2 ∧ l + 2*m/3 = 5*m/3 := by
  obtain ⟨h₁,hN⟩ := iso a a ha ha
  obtain ⟨h₂,hT⟩ := iso a e ha he
  have eq := traction_exchange hΩ he k c t a a h₁ h₂
  have hee : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have haa : ⟪a,a⟫ = 1 := by rw [real_inner_self_eq_norm_sq,ha,one_pow]
  have hae : ⟪a,e⟫ = 0 := (real_inner_comm _ _).trans hea
  rw [hN,hT] at eq
  simp only [lameTraction,inner_add_right,real_inner_smul_right,
    hee,haa,hea,hae,mul_zero,mul_one,zero_add,add_zero] at eq
  have h : l = m := mul_left_cancel₀ ht eq
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [h]
    field_simp
    ring
  · rw [(iso e e he he).2,h]
    simp only [lameTraction,inner_add_right,real_inner_smul_right,hee]
    ring
  · rw [h]
    field_simp
    ring
  rw [h]
  ring

#print axioms pairwise_ratio

end NonLocalLib.Application.P1
