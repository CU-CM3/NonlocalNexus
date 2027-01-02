module

public import NonLocalLib.Application.N11TensorMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The touching scale, separated volume and trace factors, and the distance ratio. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.FractionalRule
open MeasureTheory Filter Finset Real MvPolynomial
open NonLocalLib.Core.PowerTail

variable {X : Type*} [MeasurableSpace X] {L H : ℝ}

theorem ratio_eq (hl : 0 < L) (hh : L ≤ H) :
    ratio L H = (H-L)/H := by
  have hu := hl.trans_le hh
  have hp := (band hl hh).2.1
  rw [ratio,div_eq_iff hp.ne']
  unfold radius spread
  field_simp
  ring

theorem gap_ratio {d δ : ℝ} (hd : 0 < d) (he : 0 ≤ δ) :
    ratio (d^2) ((d+δ)^2) ≤ 2*δ/d := by
  rw [ratio_eq (by positivity) (pow_le_pow_left₀ hd.le (by linarith) _)]
  field_simp
  nlinarith [mul_nonneg hd.le (sq_nonneg δ),pow_nonneg he 3]

theorem Panel.scaled (P : Panel X) (s : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    |m * P.error s| ≤ m * P.cost s := by
  rw [abs_mul,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (P.estimate s).2.2 hm

-- claim: N11-t9@2
/-- The touching panels are in regularized coordinates. For separated
panels the square distance band comes from the gap and the sum of the
diameters. A normal projection on the boundary is bounded by the upper
distance, with its sign included in the normalized amplitude. -/
theorem panel_bounds (P : Panel X) (s : ℝ) (hs : 0 < s) :
    (∀ (σ : Type) (μ ν : Measure X) (k K : ℕ) (p : X → σ → ℝ),
      TensorExact μ ν p K → 2*k+1 ≤ K → ∀ w D : MvPolynomial σ ℝ,
        (∀ j, degreeOf j w ≤ 3) → (∀ j, degreeOf j D ≤ 2) →
        ∀ (L H : ℝ) (i : ℕ), i < 2*k →
          (∫ x, eval (p x) w * center L H (fun y => eval (p y) D) x ^ i ∂μ) =
          ∫ x, eval (p x) w * center L H (fun y => eval (p y) D) x ^ i ∂ν) ∧
    ratio P.lo P.hi = (P.hi-P.lo)/P.hi ∧ |P.error s| ≤ P.cost s ∧
    0 ≤ ratio P.lo P.hi ∧ ratio P.lo P.hi < 1 ∧
    (∀ h : ℝ, 0 < h →
      |h^(2-2*s) * P.error s| ≤ h^(2-2*s) * P.cost s) ∧
    (∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      |(A*B) * P.error s| ≤ (A*B) * P.cost s) ∧
    (∀ A ℓ : ℝ, 0 ≤ A → 0 ≤ ℓ →
      |(A*ℓ*√P.hi) * P.error s| ≤ (A*ℓ*√P.hi) * P.cost s) ∧
    (∀ d δ : ℝ, 0 < d → 0 ≤ δ → P.lo = d^2 → P.hi = (d+δ)^2 →
      ratio P.lo P.hi ≤ 2*δ/d ∧
      P.cost s ≤ (d^2)^(-(1+s)) *
        (2 * majorant (-(1+s)) (radius P.lo P.hi) * (2*δ/d)^(2*P.k))) := by
  obtain ⟨hr,hl,herr⟩ := P.estimate s
  refine ⟨fun _ _ _ _ _ _ he hk => tensor_moments he hk,ratio_eq P.pos P.bounds,herr,
    hr,hl,fun h hh => P.scaled s (by positivity),
    fun _ _ ha hb => P.scaled s (by positivity),
    fun _ _ ha hb => P.scaled s (by positivity),?_⟩
  intro d δ hd he h₁ h₂
  have hq : ratio P.lo P.hi ≤ 2*δ/d := by rw [h₁,h₂]; exact gap_ratio hd he
  have hc := majorant_nn (-(1+s)) (radius P.lo P.hi)
  have hm : d^2 ≤ midpoint P.lo P.hi := by
    unfold midpoint
    linarith [P.bounds]
  refine ⟨hq,?_⟩
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hm (by linarith))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hq _) (by positivity))
    (by positivity) (by positivity)

#print axioms ratio_eq
#print axioms gap_ratio
#print axioms panel_bounds

end NonLocalLib.Application.N11.FractionalRule
