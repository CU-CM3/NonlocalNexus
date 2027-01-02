module

public import NonLocalLib.Core.CouplingVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A measure condition for a nonlocal Poincaré inequality

An oriented part of the bonds transports the reference measure toward
a mixing region. Only measures are compared. No test-field estimate or
compact embedding is needed as input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.Coupling
open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {π W : Measure (X × X)} {f : X → ℝ}

/-- A transport plan with controlled cost. The second marginal may
accumulate on an anchor law whose independent pairs are affordable. -/
structure Drift (μ ν : Measure X) (π W : Measure (X × X)) where
  retention : ℝ
  anchor : ℝ
  cost : ℝ
  mixing : ℝ
  bound : ℝ
  retained : 0 ≤ retention
  contraction : retention < 1
  positive : 0 ≤ anchor
  cheap : 0 ≤ cost
  mixed : 0 ≤ mixing
  first : π.fst = μ
  second : π.snd ≤ ENNReal.ofReal retention • μ + ENNReal.ofReal anchor • ν
  reference : ν ≤ ENNReal.ofReal bound • μ
  transport : π ≤ ENNReal.ofReal cost • W
  pairs : ν.prod ν ≤ ENNReal.ofReal mixing • W

theorem integral_second (h : Drift μ ν π W) {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hμ : Integrable g μ) (hν : Integrable g ν) :
    Integrable (fun z => g z.2) π ∧
    (∫ z, g z.2 ∂π) ≤ h.retention * (∫ x, g x ∂μ) + h.anchor * (∫ x, g x ∂ν) := by
  have ha := hμ.smul_measure (ENNReal.ofReal_ne_top (r:=h.retention))
  have hb := hν.smul_measure (ENNReal.ofReal_ne_top (r:=h.anchor))
  have hd := ha.add_measure hb
  have hi : Integrable g (Measure.map Prod.snd π) := hd.mono_measure h.second
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable measurable_snd.aemeasurable).mp hi,?_⟩
  have hv := integral_mono_measure h.second (ae_of_all _ hg) hd
  rw [integral_add_measure ha hb,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal h.retained,ENNReal.toReal_ofReal h.positive,smul_eq_mul,smul_eq_mul] at hv
  rw [← integral_map measurable_snd.aemeasurable hi.aestronglyMeasurable]
  exact hv

theorem integral_first (h : Drift μ ν π W) {g : X → ℝ} (hμ : Integrable g μ) :
    Integrable (fun z => g z.1) π ∧
    (∫ z, g z.1 ∂π) = ∫ x, g x ∂μ := by
  have he : Measure.map Prod.fst π = μ := h.first
  have hi : Integrable g (Measure.map Prod.fst π) := he.symm ▸ hμ
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable measurable_fst.aemeasurable).mp hi,?_⟩
  rw [← integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable,he]

theorem scalar_drift (a b r : ℝ) (hr : r < 1) :
    (1-r)*(1+r)*a^2 ≤ (2*(1-r))*b^2 + 4*(b-a)^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg (b-a))
  linarith only [sq_nonneg ((1-r)*a+2*(b-a)),hp]

theorem integrated_drift (h : Drift μ ν π W) (hf : MemLp f 2 μ)
    (hν : MemLp f 2 ν) (hw : Integrable (jumpSq f) W) :
    (1-h.retention)^2 * (∫ x, f x ^ 2 ∂μ) ≤
      (2*(1-h.retention)*h.anchor) * (∫ x, f x ^ 2 ∂ν) +
      (4*h.cost) * (∫ z, jumpSq f z ∂W) := by
  obtain ⟨hi,ei⟩ := integral_first h hf.integrable_sq
  obtain ⟨hj,ej⟩ := integral_second h (fun x => sq_nonneg (f x))
    hf.integrable_sq hν.integrable_sq
  obtain ⟨hk,ek⟩ := sq_cost_control h.transport h.cheap hw
  let r := h.retention
  have hp : 0 ≤ 2*(1-r) := mul_nonneg zero_le_two (sub_nonneg.mpr h.contraction.le)
  have hu : (∫ z, ((1-r)*(1+r)) * (f z.1)^2 ∂π) ≤
      ∫ z, (2*(1-r))*(f z.2)^2 + 4 * jumpSq f z ∂π :=
    integral_mono (hi.const_mul _) ((hj.const_mul _).add (hk.const_mul _))
      (fun z => scalar_drift _ _ _ h.contraction)
  rw [integral_add (hj.const_mul _) (hk.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,ei] at hu
  dsimp [r] at hu hp
  linarith only [hu,mul_le_mul_of_nonneg_left ej hp,ek]

def Drift.constant (h : Drift μ ν π W) :=
  ((1-h.retention)*h.anchor*h.mixing + 4*h.cost) / (1-h.retention)^2

theorem Drift.nonneg (h : Drift μ ν π W) : 0 ≤ h.constant :=
  div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.contraction.le)
    h.positive) h.mixed) (mul_nonneg (by norm_num) h.cheap)) (sq_nonneg _)

/-- A bound on the variance in the reference measure from the two
measure comparisons. In particular, W itself need not have finite mass. -/
theorem poincare [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (h : Drift μ ν π W) (hf : MemLp f 2 μ) (hz : ∫ x, f x ∂μ = 0)
    (hw : Integrable (jumpSq f) W) :
    (∫ x, f x ^ 2 ∂μ) ≤ h.constant * (∫ z, jumpSq f z ∂W) := by
  have hν : MemLp f 2 ν :=
    (hf.smul_measure (ENNReal.ofReal_ne_top (r:=h.bound))).mono_measure h.reference
  let a := ∫ x, f x ∂ν
  let g := fun x => f x - a
  have hg : MemLp g 2 μ := hf.sub (memLp_const _)
  have hgν : MemLp g 2 ν := hν.sub (memLp_const _)
  have e : jumpSq g = jumpSq f := by
    funext z
    simp only [jumpSq,g,sub_sub_sub_cancel_right]
  obtain ⟨hi,hc⟩ := sq_cost_control h.pairs h.mixed hw
  rw [variance_identity hν hi] at hc
  have hd := integrated_drift h hg hgν (e.symm ▸ hw)
  rw [e] at hd
  refine (mean_minimal hf hz a).trans ?_
  have hp : 0 < (1-h.retention)^2 := sq_pos_of_pos (sub_pos.mpr h.contraction)
  rw [Drift.constant,div_mul_eq_mul_div,le_div_iff₀ hp]
  have ha : 0 ≤ (1-h.retention)*h.anchor := mul_nonneg (sub_nonneg.mpr h.contraction.le) h.positive
  change (∫ x, g x ^ 2 ∂μ) * _ ≤ _
  change 2 * (∫ x, g x ^ 2 ∂ν) ≤ _ at hc
  linarith only [hd,mul_le_mul_of_nonneg_left hc ha]

#print axioms integrated_drift
#print axioms poincare

end NonLocalLib.Core.Coupling
