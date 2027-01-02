module

public import NonLocalLib.Application.C7InteriorTheorem
public import NonLocalLib.Application.C9WeightedPreimage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interior Bessel regularity for the projected system and the Sobolev trade of order for exponent. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators FourierTransform
open scoped RealInnerProductSpace ComplexConjugate ContDiff
open C9 C9.Dirichlet E6Continue.Spectral C7Tripods

variable {n : ℕ} {s t b : ℝ}
local notation "X" => C9.Space n

-- claim: C7-result-7@2
/-- Extract a physical scalar Bessel preimage from the vector estimate. -/
theorem InSobolev.component {v : VectorField n} (hi : InSobolev t v) (j : Fin n) :
    Bessel t (get j v) := by
  have hm : Measurable (fun ξ : X => (1+freqSq ξ)^t) := by unfold freqSq; fun_prop
  apply weighted_preimage
  apply Integrable.mono_nonneg hi (hm.mul
    ((Lp.stronglyMeasurable (Dirichlet.trans n (get j v))).measurable.norm.pow_const _)).aestronglyMeasurable
  · filter_upwards with ξ
    exact mul_nonneg (Real.rpow_nonneg (by unfold freqSq; positivity) _) (sq_nonneg _)
  filter_upwards with ξ
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun k => ‖Dirichlet.trans n (get k v) ξ‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Real.rpow_nonneg (by unfold freqSq; positivity) _)

-- claim: C7-result-7@2
/-- The full-order endpoint and all indicated positive losses are valid
even for an even bounded weight on a double cone. -/
theorem local_bessel_scale [NeZero n] {Ω Λ : Set X} {a r : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hs : 0 < s) (hl : s < 1) (hr : 0 ≤ r)
    (hΛ : Cone Λ) (he : ∀ z, -z ∈ Λ ↔ z ∈ Λ)
    (m : X → ℝ) (hm : Measurable m) (hev : ∀ z, m (-z) = m z)
    (ha : 0 < a) (hb : 0 < b) (H : ∀ z, a ≤ m z ∧ m z ≤ b)
    (η : X → ℝ) (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hη : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : VectorField n, Dirichlet Ω (coneKernel s r Λ m) f u →
      ∃ v : VectorField n, (∀ᵐ x : X, v x = η x • u x) ∧
        seminorm (2*s) v ≤ C * ‖f‖ ∧
        ∀ j : Fin n, BesselRange (2*s) (get j v) 2 ∧
          ∀ t : ℝ, 0 < t → t < 1 → t < 2*s → t*2 < (n:ℝ) →
            BesselRange (2*s-t) (get j v) (ENNReal.ofReal (Embedding.starP n t 2)) := by
  obtain ⟨C,hC,h⟩ := interior_regular hΩ hs hl hr hΛ he m hm hev ha hb H η hd hk hη
  refine ⟨C,hC,?_⟩
  intro f u hu
  obtain ⟨v,hv,hsob,_,hbound⟩ := h f u hu
  refine ⟨v,hv,hbound,?_⟩
  intro j
  have hB := hsob.component j
  exact ⟨(range_iff (by positivity : 0 < 2*s) _).mpr hB,fun _ => trade_order hB⟩

-- claim: C7-result-7@2
/-- Specialize to the untruncated full radial kernel. At the critical
forcing exponent, the localized output still gains order s in that
same exponent, in addition to the full order 2s in L². -/
theorem full_kernel_scale [NeZero n] {Ω : Set X}
    (hΩ : Bornology.IsBounded Ω) (hs : 0 < s) (hl : s < 1)
    (η : X → ℝ) (hd : ContDiff ℝ ∞ η) (hk : HasCompactSupport η)
    (hη : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : VectorField n,
      Dirichlet Ω (coneKernel s 0 univ (fun _ => 1)) f u →
      ∃ v : VectorField n, (∀ᵐ x : X, v x = η x • u x) ∧
        seminorm (2*s) v ≤ C * ‖f‖ ∧
        ∀ j : Fin n, BesselRange (2*s) (get j v) 2 ∧
          ((2*s < (n:ℝ)) → BesselRange s (get j v) (ENNReal.ofReal (Embedding.starP n s 2))) ∧
          ∀ t : ℝ, 0 < t → t < 1 → t < 2*s → t*2 < (n:ℝ) →
            BesselRange (2*s-t) (get j v) (ENNReal.ofReal (Embedding.starP n t 2)) := by
  obtain ⟨w,hw⟩ := exists_ne (0:X)
  have hΛ : Cone (univ : Set X) := ⟨isOpen_univ,⟨w,mem_univ w,hw⟩,
    fun _ _ _ _ => mem_univ _⟩
  obtain ⟨C,hC,h⟩ := local_bessel_scale hΩ hs hl (r:=0) le_rfl hΛ
    (fun _ => iff_of_true (mem_univ _) (mem_univ _)) (fun _ => 1) measurable_const
    (fun _ => rfl) one_pos one_pos (fun _ => ⟨le_rfl,le_rfl⟩) η hd hk hη
  refine ⟨C,hC,?_⟩
  intro f u hu
  obtain ⟨v,hv,hb,hj⟩ := h f u hu
  refine ⟨v,hv,hb,fun j => ⟨(hj j).1,?_,(hj j).2⟩⟩
  intro hdim
  have hq := (hj j).2 s hs hl (by linarith) (by linarith)
  rwa [show 2*s-s = s by ring] at hq

namespace InSobolev
#print axioms component
end InSobolev
#print axioms local_bessel_scale
#print axioms full_kernel_scale

end NonLocalLib.Application.C7.Interior
