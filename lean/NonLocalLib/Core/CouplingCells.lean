module

public import NonLocalLib.Core.CouplingDrift
import Mathlib.Tactic.Positivity

/-!
# Moving mass between cells

A countable collection of cells is enough. Each cell sends its mass
to the law of its parent. The root sends to itself. All congestion
tests are on masses and measures, independent of the field.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.Coupling
open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {π W : Measure (X × X)} {f : X → ℝ}

variable {ι : Type*} [DecidableEq ι]
  (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)]
  (m : ι → ℝ) (p : ι → ι)

/-- The given mass distribution, allowing overlapping probability laws. -/
def mixture := Measure.sum (fun i => ENNReal.ofReal (m i) • P i)

/-- Independent sampling in the assigned parent, conditional on the cell. -/
def upstream := Measure.sum (fun i => ENNReal.ofReal (m i) • (P i).prod (P (p i)))

def inflow (j : ι) := ∑' i, if p i = j then ENNReal.ofReal (m i) else 0

omit [DecidableEq ι] in
theorem upstream_fst : (upstream P m p).fst = mixture P m := by
  ext s hs
  rw [Measure.fst_apply hs,upstream,mixture,Measure.sum_apply _ (measurable_fst hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [smul_apply,smul_apply,← Measure.fst_apply hs,Measure.fst_prod]

theorem upstream_snd (s : Set X) (hs : MeasurableSet s) :
    (upstream P m p).snd s = ∑' j, inflow m p j * P j s := by
  rw [Measure.snd_apply hs,upstream,Measure.sum_apply _ (measurable_snd hs)]
  simp_rw [inflow,← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun i => ?_
  rw [smul_apply,← Measure.snd_apply hs,Measure.snd_prod]
  simp [ite_mul]

theorem upstream_bound (o : ι) (r b : ℝ)
    (budget : ∀ j, inflow m p j ≤ ENNReal.ofReal r * ENNReal.ofReal (m j) +
      (if j = o then ENNReal.ofReal b else 0)) :
    (upstream P m p).snd ≤ ENNReal.ofReal r • mixture P m + ENNReal.ofReal b • P o := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [upstream_snd P m p s hs,add_apply,smul_apply,
    smul_apply,mixture,Measure.sum_apply _ hs]
  refine (tsum_le_tsum (fun j => mul_le_mul_left (budget j) (P j s))).trans ?_
  simp only [add_mul,ite_mul,zero_mul,tsum_add,tsum_ite_eq,
    mul_assoc,ENNReal.tsum_mul_left,smul_apply,smul_eq_mul]
  exact le_rfl

omit [DecidableEq ι] in
theorem root_control {Y : Type*} [MeasurableSpace Y] (Q : ι → Measure Y) (o : ι)
    (ho : 0 < m o) : Q o ≤ ENNReal.ofReal (m o)⁻¹ • mixture Q m := by
  have hle : ENNReal.ofReal (m o) • Q o ≤ mixture Q m := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [mixture,Measure.sum_apply _ hs]
    exact le_tsum (f:=fun i => (ENNReal.ofReal (m i) • Q i) s) o
  have hmul : ENNReal.ofReal (m o)⁻¹ • (ENNReal.ofReal (m o) • Q o) ≤
      ENNReal.ofReal (m o)⁻¹ • mixture Q m := by
    apply Measure.le_iff.mpr
    intro s _
    rw [smul_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (hle s) _
  rwa [smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr ho.le),
    inv_mul_cancel₀ ho.ne',ENNReal.ofReal_one,one_smul] at hmul

/-- Build both the transport and the anchor comparison from the same
directed edge bound. No additional mixing hypothesis is required. -/
def cellDrift (o : ι) (ho : 0 < m o) (hroot : p o = o)
    {r b C : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (budget : ∀ j, inflow m p j ≤ ENNReal.ofReal r * ENNReal.ofReal (m j) +
      (if j = o then ENNReal.ofReal b else 0))
    (hedge : upstream P m p ≤ ENNReal.ofReal C • W) :
    Drift (mixture P m) (P o) (upstream P m p) W where
  retention := r
  anchor := b
  cost := C
  mixing := (m o)⁻¹*C
  bound := (m o)⁻¹
  retained := hr
  contraction := hr'
  positive := hb
  cheap := hC
  mixed := mul_nonneg (inv_nonneg.mpr ho.le) hC
  first := upstream_fst P m p
  second := upstream_bound P m p o r b budget
  reference := root_control m P o ho
  transport := hedge
  pairs := by
    have h := root_control m (fun i => (P i).prod (P (p i))) o ho
    rw [hroot] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr ho.le),← smul_smul]
    apply Measure.le_iff.mpr
    intro s _
    rw [smul_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (hedge s) _

#print axioms upstream_bound
#print axioms cellDrift

end NonLocalLib.Core.Coupling
