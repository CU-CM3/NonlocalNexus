module

public import NonLocalLib.Application.P5ExteriorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Comparing displacements with different collars

Two horizons can be compared with the same angular average.
The full exterior diagonal prevents the estimate from losing the
mass close to the boundary.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment BoundedAverage
variable {d : ℕ} {Ω U : Set (V d)} {ρ g : ℝ → ℝ} {δ D B : ℝ}
    {f : V d → V d} {w : V d → ℝ}

variable {u v : H Ω} {k : V d → V d}

theorem Minorant.chord_difference (hw : Minorant ρ D B w)
    (h : Extends u f) (h' : Extends v k) :
    (∫ z, w z * chord (f-k) z) ≤
    2*((∫ z, w z * chord f z) + ∫ z, w z * chord k z) := by
  have eq {a : V d → V d} (hi : Integrable (shifted w a) (volume.prod volume)) :
      (∫ p, shifted w a p ∂volume.prod volume) = ∫ z, w z * chord a z := by
    rw [integral_prod _ hi]
    simp_rw [integral_chord]
  have hi := hw.shiftable h.square h.meas
  have hj := hw.shiftable h'.square h'.meas
  have ha := hw.shiftable (h.difference h').square (h.difference h').meas
  rw [← eq ha,← eq hi,← eq hj,← integral_add hi hj,← integral_const_mul]
  apply integral_mono ha ((hi.add hj).const_mul 2)
  intro p
  simp only [Pi.add_apply,shifted,Pi.sub_apply,inner_sub_left]
  linarith only [mul_nonneg (hw.nonneg p.1)
    (sq_nonneg (⟪f (p.2+p.1),axis p.1⟫ - ⟪f p.2,axis p.1⟫ +
      (⟪k (p.2+p.1),axis p.1⟫ - ⟪k p.2,axis p.1⟫)))]

structure Budget (Ω : Set (V d)) (g : ℝ → ℝ) (δ L : ℝ) (u : H Ω) : Prop where
  pos : 0 < δ
  collar : Confined (inset Ω δ) u
  finite : Integrable (squareDensity (leading d g δ) u) (both Ω)
  bound : energy (leading d g δ) u ≤ L

variable {L ε : ℝ}

theorem Budget.estimate (h : Budget Ω g δ L u)
    (hΩ : IsOpen Ω) (hg : Density d g) (ha : Shape g)
    (hw : Minorant (leading d g D) D B w) (hd : δ ≤ D) :
    ∃ f, Extends u f ∧ (∫ z, w z * chord f z) ≤ price d D * L := by
  obtain ⟨ho,hc,ht⟩ := inset_geometry Ω h.pos
  have hi := subset_closure.trans hc
  let f := zeroField (inset Ω δ) u
  have he : Extends u f := by
    refine ⟨h.collar.incident,fun x hx => indicator_of_notMem (fun h' => hx (hi h')) _,
      (Lp.stronglyMeasurable u).measurable.indicator ho.measurableSet,
      zeroField_mem ho.measurableSet hi u⟩
  have hp (r : ℝ) (hr : 0 ≤ r) : 0 ≤ leading d g δ r :=
    div_nonneg (div_nonneg (hg.pos _ (div_nonneg hr h.pos.le))
      (pow_nonneg h.pos.le _)) (sq_nonneg r)
  obtain ⟨hi',hb⟩ := h.collar.shifted_control hΩ.measurableSet ht hp h.finite
  exact ⟨f,he,(hw.transfer hg ha h.pos hd he.square he.meas hi').trans
    (mul_le_mul_of_nonneg_left (hb.trans h.bound) (price_nonneg _ _))⟩

theorem Budget.difference [IsFiniteMeasure (fieldMeasure Ω)]
    (h : Budget Ω g δ L u) (h' : Budget Ω g ε L v)
    (hΩ : IsOpen Ω) (hg : Density d g) (ha : Shape g)
    (hw : Minorant (leading d g D) D B w) (hd : δ ≤ D) (hd' : ε ≤ D)
    (hm : innerMoment d (leading d g D) D = 1) :
    1 / 2 * ‖u-v‖ ^ 2 ≤ (d:ℝ) * (4 * price d D * L +
      2 * ∫ p, mixed (projector w) (u-v) (u-v) p ∂both Ω) := by
  obtain ⟨f,hf,hf'⟩ := h.estimate hΩ hg ha hw hd
  obtain ⟨k,hk,hk'⟩ := h'.estimate hΩ hg ha hw hd'
  have hb := hw.balance hΩ.measurableSet (hf.difference hk)
  rw [hm] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ?_ _) (Nat.cast_nonneg _))
  linarith only [hw.chord_difference hf hk,hf',hk']

#print axioms Budget.difference

end NonLocalLib.Application.P5
