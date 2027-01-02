module

public import NonLocalLib.Application.C9IntermediateOrder
public import NonLocalLib.Application.C9Potential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fractional Hilbert version of all seven properties of the Bessel scale. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Hilbert
open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal NNReal Classical BigOperators FourierTransform SchwartzMap ComplexConjugate
open NonLocalLib.Core.BesselScale NonLocalLib.Core.RadialDerivative
open C9.Dirichlet hiding decode

variable {n : ℕ} [NeZero n] {s : ℝ}
local notation "X" => C9.Space n

-- claim: C9-t2-2@2
/-- Parts (a)–(g) at exponent two and fractional order. The test and
dual assertions use the complex Fourier chart. The real functions in
the convolution range have a physical double-integral criterion with
two-sided norm bounds. Morrey exponents are strictly positive. -/
theorem fractional_properties (hs : 0 < s) (hl : s < 1) :
    (∀ φ : 𝓢(X, ℂ), decode (2 * π) s (tests (2 * π) s φ) = (φ : 𝓢'(X, ℂ))) ∧
    Dense (tests (E := X) (2 * π) s '' {φ | HasCompactSupport (φ : X → ℂ)}) ∧
    (∀ L : StrongDual ℂ (Data X), ∃! w : Data X, ‖w‖ = ‖L‖ ∧
      ∀ φ : 𝓢(X, ℂ),
        decode (2 * π) (-s) w (conjugateTest φ) = conj (L (tests (2 * π) s φ))) ∧
    (∀ t : ℝ, t ≤ s → ∃ M : Data X →L[ℂ] Data X, ‖M‖ ≤ 1 ∧
      ∀ w, decode (2 * π) t (M w) = decode (2 * π) s w) ∧
    ∀ u : Field n,
      (BesselRange s u 2 → ∀ t q : ℝ, 0 < t → t < s → t*2 < (n:ℝ) →
        2 ≤ q → q ≤ Embedding.starP n t 2 → BesselRange (s-t) u (ENNReal.ofReal q)) ∧
      (BesselRange s u 2 → ∀ μ : ℝ, 0 < μ → μ ≤ s-n/2 →
        ∃ (v : X → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous v ∧ v =ᵐ[volume] u ∧
          ∀ x y, |v x-v y| ≤ C*‖x-y‖^μ) ∧
      (BesselRange s u 2 ↔ Gagliardo s u) ∧
      (BesselRange s u 2 → ∃ w : Field n, u = J n s w ∧
        ‖w‖^2 ≤ physicalSq s u ∧ physicalSq s u ≤ 2 * ‖w‖^2) ∧
      (∀ ε : ℝ, 0 < ε → ε < s →
        (BesselRange (s+ε) u 2 → Gagliardo s u) ∧
        (Gagliardo s u → BesselRange (s-ε) u 2)) := by
  obtain ⟨ha,hb,hc,hd⟩ := C9Potential.hilbertScale (E:=X) s
  refine ⟨ha,hb,hc,hd,?_⟩
  intro u
  have he := (physical_chart hs hl u).1
  refine ⟨fun hu _ _ ht ht' => intermediate_range hu ht (ht'.trans hl) ht',?_,he,?_,?_⟩
  · intro hu μ hμ h'
    have hp : 0 < μ+(n:ℝ)/2 := by positivity
    have hle : μ+(n:ℝ)/2 ≤ s := by linarith
    have h := strict_morrey hp (hle.trans_lt hl) (by linarith : (n:ℝ) < (μ+n/2)*2) u
      (lower_range hu hp hle)
    rwa [add_sub_cancel_right] at h
  · intro hu
    obtain ⟨w,hw⟩ := (range_iff hs u).mp hu
    refine ⟨w,?_,physical_norm hs hl hw⟩
    apply trans_inj
    apply Lp.ext
    filter_upwards [hw,(bessel_symbol hs.le).apply w] with ξ ha hb
    exact ha.trans hb.symm
  · intro ε hε hε'
    exact ⟨fun h => he.mp (lower_range h hs (by linarith)),
      fun h => lower_range (he.mpr h) (sub_pos.mpr hε') (by linarith)⟩

#print axioms fractional_properties

end NonLocalLib.Application.C9.Hilbert
