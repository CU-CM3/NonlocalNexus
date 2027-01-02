module

public import NonLocalLib.Core.PositiveHolder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A jump of the initial data precludes a uniform positive-time Hölder constant. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.PositiveHolder
open MeasureTheory Filter Topology Real Set Metric
open scoped NNReal ENNReal

/-- The unit interval indicator has no positive Hölder exponent, even
after discarding an arbitrary set of measure zero. -/
theorem jump {α C : ℝ} (hα : 0 < α) {S : Set ℝ}
    (hS : ∀ᵐ x : ℝ, x ∈ S)
    (bound : ∀ x ∈ S, ∀ y ∈ S,
      dist ((Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x)
        ((Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) y) ≤ C * dist x y ^ α) : False := by
  have hc : Continuous (fun r : ℝ => C * r ^ α) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hα.le))
  have hz : (0:ℝ) ∈ (fun r : ℝ => C * r ^ α) ⁻¹' Iio 1 := by
    simp [Real.zero_rpow hα.ne']
  obtain ⟨δ, hδ, hsmall⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hc) _ hz
  have hr : 0 < min (δ/2) (1:ℝ) := by positivity
  obtain ⟨x, hx, hxS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hr)).ne' (ae_restrict_of_ae hS)
  have hl : -(δ/2) < 0 := by linarith
  obtain ⟨y, hy, hyS⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl)).ne' (ae_restrict_of_ae hS)
  have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hyI : y ∉ Ioo (0:ℝ) 1 := fun hy' => (not_lt.mpr hy.2.le) hy'.1
  have hxy : dist x y ∈ ball (0:ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq,
      abs_of_pos (sub_pos.mpr (hy.2.trans hx.1))]
    linarith [hx.2.trans_le (min_le_left _ _), hy.1]
  have h := bound x hxS y hyS
  rw [indicator_of_mem hxI, indicator_of_notMem hyI, Real.dist_eq, sub_zero, abs_one] at h
  exact (not_lt.mpr h) (hsmall hxy)

/-- No choice of representatives on a sequence of time slices converging
in L¹ to the jump can have a common spatial Hölder constant. -/
theorem no_uniform_jump {α C : ℝ} (hα : 0 < α) {f : Lp ℝ 1 (volume : Measure ℝ)}
    (hf : ⇑f =ᵐ[volume] (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)))
    {F : ℕ → Lp ℝ 1 (volume : Measure ℝ)} {w : ℕ → ℝ → ℝ}
    (ht : Tendsto F atTop (𝓝 f)) (hw : ∀ i, w i =ᵐ[volume] F i) :
    ¬ ∀ i x y, dist (w i x) (w i y) ≤ C * dist x y ^ α := by
  intro bound
  obtain ⟨S,hS,hs⟩ := initial_modulus ht hw bound
  let T := {x | x ∈ S ∧ f x = (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x}
  have hT : ∀ᵐ x, x ∈ T := hS.and hf
  apply jump (C := C) hα hT
  intro x hx y hy
  rw [← hx.2, ← hy.2]
  exact hs x hx.1 y hy.1

#print axioms jump
#print axioms no_uniform_jump

end NonLocalLib.Core.PositiveHolder
