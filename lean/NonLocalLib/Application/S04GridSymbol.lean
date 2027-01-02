module

public import NonLocalLib.Application.S04SpatialGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · the unit-circle symbol of the semidiscrete operator

Use a bilateral series on the full line with absolute summability.
The weights in (31) multiply characters in the two opposite directions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S04

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open LinearEvolution CircleQuadrature
open scoped lp
variable {M N : ℕ} {a : ℕ → ℝ} {T : ℝ}

/-- The paper's z is exp(−2πiθ). Thus χ j is z^(-j). -/
def χ (θ : Turn) (j : ℤ) := AddCircle.fourier j θ

theorem χ_norm (θ : Turn) (j : ℤ) : ‖χ θ j‖ = 1 := by simp [χ]

def evaluate (θ : Turn) : Grid →L[ℝ] ℂ :=
  let S : Grid →L[ℝ] ℂ := lp.tsumCLM ℝ ℤ ℂ
  let W : Operator := weighted (Equiv.refl ℤ) (χ θ) (fun j => (χ_norm θ j).le)
  S.comp W

theorem as_series (θ : Turn) (u : Grid) :
    evaluate θ u = series (fun j => u j) θ := rfl

theorem shift_eval (θ : Turn) (k : ℤ) (u : Grid) :
    evaluate θ (move k u) = χ θ (-k) * evaluate θ u := by
  change (∑' j : ℤ, χ θ j * (move k u j)) = χ θ (-k) * (∑' j : ℤ, χ θ j * u j)
  rw [← tsum_mul_left, ← (Equiv.addRight k).tsum_eq
    (fun j : ℤ => χ θ (-k) * (χ θ j * u j))]
  apply tsum_congr
  intro i
  change χ θ i * (move k u i) = χ θ (-k) * (χ θ (i + k) * u (i + k))
  rw [move_at, ← mul_assoc]
  simp only [χ, ← AddCircle.fourier_add]
  rw [show -k + (i + k) = i by abel]

/-- This is −ω(z) for the stencil (31). -/
def symbol (M : ℕ) (a : ℕ → ℝ) (θ : Turn) :=
  ∑ m ∈ Finset.Icc 1 M, a m • (χ θ m - 2 + χ θ (-(m : ℤ)))

theorem diagonal (M : ℕ) (a : ℕ → ℝ) (θ : Turn) (u : Grid) :
    evaluate θ (stencil M a u) = symbol M a θ * evaluate θ u := by
  simp only [stencil, FunLike.coe_sum, Finset.sum_apply, map_sum, symbol, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  simp [shift_eval, two_smul]
  ring

/-- Multiplication by the spectral parameter, as a real linear map. -/
def scale (lam : ℂ) : ℂ →L[ℝ] ℂ := lam • ContinuousLinearMap.id ℝ ℂ

theorem scalar_flow (lam z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    prop (scale lam) t z = Complex.exp (t • lam) * z := by
  let u (r : ℝ) := NormedSpace.exp (r • lam) * z
  have sol : Solves (scale lam) (fun _ => 0) z t u := by
    refine ⟨by simp [u], ?_⟩
    intro r _
    rw [add_zero]
    have d := (hasDerivAt_exp_smul_const' lam r).mul_const z
    rw [mul_assoc] at d
    exact d.hasDerivWithinAt
  have e := sol.eq_response continuousOn_const (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  simpa [response, u, Complex.exp_eq_exp_ℂ] using e.symm

theorem scalar_response (lam : ℂ) {b : ℝ → ℂ} (hb : ContinuousOn b (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    response (scale lam) b 0 t =
      ∫ s in (0 : ℝ)..t, Complex.exp ((t-s) • lam) * b s := by
  rw [duhamel _ hb _ ht, map_zero, zero_add]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  exact scalar_flow _ _ (sub_nonneg.mpr hs.2)

end NonLocalLib.Application.S04
