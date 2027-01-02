module

public import NonLocalLib.Application.P5UnitCollar
public import NonLocalLib.Application.P5StableSolve
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Uniform solutions on the shrinking collar

Mengesha and Du (2014), estimates in the proof of Theorem 5.4. The
smallness threshold depends only on the ambient region, the dimension
and the absolute integral of the unscaled signed kernel. We obtain
existence, uniqueness and the estimates without a spectral exclusion.
Compactness and identification of the limit are separate issues.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

open Probe Module

variable {g a : ℝ → ℝ} {δ : ℝ}

theorem Signed.rescaled (ha : Signed d a) (hδ : 0 < δ) :
    Signed d (rescale d a δ) ∧ total d (rescale d a δ) = total d a := by
  have he (z : V d) : rescale d a δ ‖z‖ = a ‖δ⁻¹ • z‖ / δ^d := by
    rw [rescale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),div_eq_inv_mul ‖z‖]
  refine ⟨⟨(ha.measurable.comp (measurable_id.div_const δ)).div_const _, ?_⟩, ?_⟩
  · simp_rw [he]
    exact (ha.integrable.comp_smul (inv_ne_zero hδ.ne')).div_const _
  unfold total
  simp_rw [he,abs_div,abs_of_pos (pow_pos hδ d)]
  rw [integral_div,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : V d => |a ‖z‖|) hδ.le,smul_eq_mul,finrank_euclideanSpace_fin]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

def VolumeSolution (Ω U : Set (V d)) (ρ a : ℝ → ℝ) (t : ℝ) (b : H Ω)
    (u : State Ω U ρ) :=
  ∀ v, paired ρ (J Ω U ρ u) (J Ω U ρ v) +
    t * negativeF a (J Ω U ρ u) (J Ω U ρ v) = ⟪b,J Ω U ρ v⟫

theorem quantitative_solution (hm : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (ha : Signed d a) (C t : ℝ) (hC : 0 ≤ C) (ht : |t| * (8 * total d a) * C ≤ 1/2)
    (hc : ∀ u, ‖J Ω U ρ u‖ ^ 2 ≤ C * energy ρ (J Ω U ρ u)) (b : H Ω) :
    ∃ u, VolumeSolution Ω U ρ a t b u ∧ (∀ w, VolumeSolution Ω U ρ a t b w → w = u) ∧
      ‖J Ω U ρ u‖ ^ 2 + energy ρ (J Ω U ρ u) ≤ (2 * (C+1) * ‖b‖) ^ 2 := by
  obtain ⟨B,hB⟩ := ha.form Ω
  have ht₀ : 0 ≤ total d a := integral_nonneg fun _ => abs_nonneg _
  have hs (u : State Ω U ρ) : ‖S Ω U ρ u‖ ^ 2 = energy ρ (J Ω U ρ u) := by
    have n : ‖u‖ ^ 2 = ‖J Ω U ρ u‖ ^ 2 + ‖S Ω U ρ u‖ ^ 2 := norm_split u
    apply add_left_cancel (a:=‖J Ω U ρ u‖ ^ 2)
    rw [← n]
    exact (hilbertGraph Ω ρ hp).2.2.2 (show admissible Ω U ρ from u).val
  have hi (u v : State Ω U ρ) :
      ⟪S Ω U ρ u,S Ω U ρ v⟫ = paired ρ (J Ω U ρ u) (J Ω U ρ v) := by
    apply add_left_cancel (a:=⟪J Ω U ρ u,J Ω U ρ v⟫)
    exact (energy_inner Ω hm hp).2.2.1 (show admissible Ω U ρ from u).val
      (show admissible Ω U ρ from v).val
  have hb (z : H Ω) : |B z z| ≤ 8 * total d a * ‖z‖ ^ 2 := by
    rw [hB]
    exact (ha.bound z z).trans_eq (by ring)
  simpa only [VolumeSolution,hi,hB,hs] using
    stable_solve (J Ω U ρ) (S Ω U ρ) B C (8 * total d a) t hC (by positivity)
      (fun u => norm_split u) (fun u => by rw [hs]; exact hc u) hb ht b

-- claim: P5-result-7@2
/-- Section 5 through the uniform estimates. Every positive horizon at
most one admits a unique weak solution for the same range of signed
parameters. The estimate controls both squared norms. This step does
not assert convergence of displacements or a value for the local modulus. -/
theorem uniform_response [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (ha : Signed d a) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, |t| ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ b : H Ω,
      let U := inset Ω δ
      let ρ := leading d g δ
      let F := rescale d a δ
      ∃ u, VolumeSolution Ω U ρ F t b u ∧ (∀ w, VolumeSolution Ω U ρ F t b w → w = u) ∧
        ‖J Ω U ρ u‖ ^ 2 + energy ρ (J Ω U ρ u) ≤
          (2 * (uniformBound d Ω + 1) * ‖b‖) ^ 2 := by
  have hC : 0 ≤ uniformBound d Ω := mul_nonneg (by positivity) (sq_nonneg _)
  have hM : 0 ≤ total d a := integral_nonneg fun _ => abs_nonneg _
  let P := 8 * total d a * uniformBound d Ω + 1
  have hP : 0 < P := by unfold P; positivity
  refine ⟨(1/2) / P, by positivity, ?_⟩
  intro t ht δ hδ h₁ b
  obtain ⟨hm,hp,_,_⟩ := unit_moment hg hδ h₁
  obtain ⟨hF,hN⟩ := ha.rescaled hδ
  refine quantitative_solution hm hp hF _ _ hC ?_ (uniform_poincare hΩ hb hg hδ h₁) b
  rw [hN, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg t)).trans ((le_div_iff₀ hP).mp ht)

#print axioms uniform_response

end NonLocalLib.Application.P5
