module

public import NonLocalLib.Application.N11FractionalBand
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinatewise polynomial exactness implies the signed centered moments. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.FractionalRule
open MeasureTheory MvPolynomial

variable {X σ : Type*} [MeasurableSpace X] {μ ν : Measure X} {k K : ℕ}

def TensorExact (μ ν : Measure X) (p : X → σ → ℝ) (K : ℕ) : Prop :=
  ∀ F : MvPolynomial σ ℝ, (∀ j, degreeOf j F < 2*K) →
    (∫ x, eval (p x) F ∂μ) = ∫ x, eval (p x) F ∂ν

-- claim: N11-t9@2
/-- For degree at most three in the signed amplitude and at most two
in the squared distance, coordinate order 2k+1 suffices for 2k moments.
No exactness of the nonpolynomial kernel is assumed. -/
theorem tensor_moments {p : X → σ → ℝ} (hExact : TensorExact μ ν p K)
    (hk : 2*k+1 ≤ K) (w D : MvPolynomial σ ℝ)
    (hw : ∀ j, degreeOf j w ≤ 3) (hD : ∀ j, degreeOf j D ≤ 2)
    (L H : ℝ) (i : ℕ) (hi : i < 2*k) :
    (∫ x, eval (p x) w * center L H (fun y => eval (p y) D) x ^ i ∂μ) =
      ∫ x, eval (p x) w * center L H (fun y => eval (p y) D) x ^ i ∂ν := by
  let Z := D * C (midpoint L H)⁻¹ - 1
  have hz (j : σ) : degreeOf j Z ≤ 2 := by
    exact (degreeOf_sub_le _ _ _).trans (max_le
      ((degreeOf_mul_C_le ..).trans (hD j)) (by rw [degreeOf_one]; norm_num))
  have hf (j : σ) : degreeOf j (w * Z ^ i) < 2*K := by
    have h := (degreeOf_mul_le j w (Z ^ i)).trans (Nat.add_le_add (hw j)
      ((degreeOf_pow_le j Z i).trans (Nat.mul_le_mul_left i (hz j))))
    omega
  simpa [Z,center,div_eq_mul_inv] using hExact (w*Z^i) hf

#print axioms tensor_moments

end NonLocalLib.Application.N11.FractionalRule
