module

public import NonLocalLib.Application.P1
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# P1 · First variation with the reference vector fixed

Silling (2000), pp. 187–188, (53)–(54) and (57). The small-o statement
uses differentiability at zero alone. The stated quadratic remainder
requires additional regularity and is recorded separately.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P1

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Asymptotics

def micro (f : E → E → E) (ξ : E) := fderiv ℝ (fun η => f η ξ) 0

def error (f : E → E → E) (ξ η : E) := f η ξ - (f 0 ξ + micro f ξ η)

theorem reverse_micro (f : E → E → E) (ξ : E)
    (hd : DifferentiableAt ℝ (fun η => f η ξ) 0)
    (hs : ∀ η, f (-η) (-ξ) = -f η ξ) : micro f (-ξ) = micro f ξ := by
  have hneg := (hasFDerivAt_id (𝕜:=ℝ) (0:E)).neg
  have h : HasFDerivAt (fun η => f η ξ) (micro f ξ) (-(0:E)) := by
    rw [neg_zero]; exact hd.hasFDerivAt
  have h₁ := (h.comp (0:E) hneg).neg
  have hf : (fun η : E => -f (-η) ξ) = (fun η => f η (-ξ)) := by
    funext η
    simpa only [neg_neg] using (hs (-η)).symm
  have he : -((micro f ξ).comp (-ContinuousLinearMap.id ℝ E)) = micro f ξ := by
    ext η
    simp
  change HasFDerivAt (fun η => -f (-η) ξ)
    (-((micro f ξ).comp (-ContinuousLinearMap.id ℝ E))) 0 at h₁
  rw [hf,he] at h₁
  exact h₁.fderiv

-- claim: P1-result-3@2
/-- The affine force retains its possible nonzero reference value.
The micromodulus is unique and even under pair reversal. A Lipschitz
bound for changes of the derivative from zero yields a quadratic
estimate on the entire ball and a big-O remainder. -/
theorem fixed_bond (f : E → E → E) (ξ : E)
    (hd : DifferentiableAt ℝ (fun η => f η ξ) 0) :
    HasFDerivAt (fun η => f η ξ) (micro f ξ) 0 ∧
    (∀ A : E →L[ℝ] E, HasFDerivAt (fun η => f η ξ) A 0 → A = micro f ξ) ∧
    (error f ξ =o[𝓝 0] fun η => η) ∧
    ((∀ η, f (-η) (-ξ) = -f η ξ) → micro f (-ξ) = micro f ξ) ∧
    ∀ (D : E → E →L[ℝ] E) (r K : ℝ), 0 < r → 0 ≤ K →
      (∀ z, ‖z‖ ≤ r → HasFDerivAt (fun η => f η ξ) (D z) z) →
      (∀ z, ‖z‖ ≤ r → ‖D z - D 0‖ ≤ K * ‖z‖) →
      (∀ η, ‖η‖ ≤ r → ‖error f ξ η‖ ≤ K * ‖η‖ ^ 2) ∧
      (error f ξ =O[𝓝 0] fun η => ‖η‖ ^ 2) := by
  refine ⟨hd.hasFDerivAt, fun _ h => h.fderiv.symm, ?_, reverse_micro f ξ hd, ?_⟩
  · unfold error micro
    simpa only [sub_add_eq_sub_sub,sub_zero] using hd.hasFDerivAt.isLittleO
  intro D r K hr hk hd' hl
  obtain ⟨h₀,h⟩ := linearize f ξ D hr.le hk hd' hl
  have hb (η : E) (hη : ‖η‖ ≤ r) : ‖error f ξ η‖ ≤ K * ‖η‖ ^ 2 := by
    rw [error, micro, h₀.fderiv]
    exact h η hη
  refine ⟨hb,IsBigO.of_bound K ?_⟩
  filter_upwards [ball_mem_nhds (0:E) hr] with η hη
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖η‖)]
  exact hb _ (by simpa only [mem_ball,dist_zero_right] using (show dist η 0 ≤ r from hη.le))

#print axioms fixed_bond

end NonLocalLib.Application.P1
