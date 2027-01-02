module

public import NonLocalLib.Application.I5ConformingPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · convergence with boundary approximation

The discrete graph pairs approximate the affine state and the homogeneous
adjoint. These are the two actual approximation requirements used by the proof.
The estimate retains both observation errors as well as the two energy errors.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- claim: I5-result-2@2
/-- Approximation of the pair in the correct affine class implies convergence
of both graph quantities and the optimal control as in (5.8). -/
theorem coupled_convergence {V : Submodule ℝ (F × H)}
    {W : ℕ → Submodule ℝ (F × H)} (conforming : ∀ n, W n ≤ V)
    {β C : ℝ} (hβ : 0 < β) (hc : 0 ≤ C) (obs : ∀ v ∈ V, ‖v.2‖ ≤ C * ‖v.1‖)
    {g u w : F × H} {t f : H} {d a b : ℕ → F × H} {k : ℕ → H}
    (exactSol : System V g t β u w f) (disc : ∀ n, System (W n) (d n) t β (a n) (b n) (k n))
    (p q : ℕ → F × H) (hp : ∀ n, p n - d n ∈ W n) (hq : ∀ n, q n ∈ W n)
    (approx : Tendsto (fun n => size (u - p n) + size (w - q n)) atTop (𝓝 0)) :
    Tendsto (fun n => size (u - a n) + size (w - b n) + ‖f - k n‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => add_nonneg
    (add_nonneg (size_nonneg _) (size_nonneg _)) (norm_nonneg _))
    (fun n => coupled_cea (conforming n) hβ hc obs exactSol (disc n) _ _ (hp n) (hq n))
  simpa only [mul_zero] using approx.const_mul (factor β C)

#print axioms coupled_convergence

end NonLocalLib.Application.I5
