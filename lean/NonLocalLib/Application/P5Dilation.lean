module

public import NonLocalLib.Application.P5LongChord
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Fixed-scale comparison across a vanishing horizon

Use one fixed bounded minorant for all horizons at most D.
Only the projected differences of the zero extension enter the
right side. The dilation factor absorbs the chain length and the
Jacobian, with no lower bound on the profile.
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

def shortProfile (d : ℕ) (g : ℝ → ℝ) (δ : ℝ) :=
  short (profile (d:=d) (leading d g δ)) δ

def price (d : ℕ) (D : ℝ) := D^2 * 2^(d+2)

theorem price_nonneg (d : ℕ) (D : ℝ) : 0 ≤ price d D := by
  unfold price
  positivity

theorem integral_chord (k : V d → ℝ) (f : V d → V d) (z : V d) :
    (∫ x, shifted k f (z,x)) = k z * chord f z := by
  simp only [shifted,chord,integral_const_mul]

theorem Minorant.chord_step (hw : Minorant (leading d g D) D B w)
    (hg : Density d g) (ha : Shape g) (hδ : 0 < δ) (hD : 0 < D)
    (hf : MemLp f 2 volume) (hfm : Measurable f)
    {m : ℕ} (hm : 0 < m) (he : D ≤ m*δ) (he' : (m:ℝ)*δ ≤ 2*D) (z : V d) :
    (m:ℝ)^d * (w ((m:ℝ) • z) * chord f ((m:ℝ) • z)) ≤
      price d D * (shortProfile d g δ z * chord f z) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ shortProfile d g δ z := by
    rw [shortProfile,short]
    split
    · exact div_nonneg (div_nonneg (hg.pos _ (by positivity)) (by positivity)) (sq_nonneg _)
    exact le_rfl
  by_cases h : ‖(m:ℝ) • z‖ < D
  · by_cases hz : z = 0
    · rw [hz,smul_zero,hw.origin,zero_mul,mul_zero]
      exact mul_nonneg (price_nonneg _ _) (mul_nonneg (hz ▸ hn) (chord_nonneg _ _))
    have h₀ := hw.smaller ((m:ℝ) • z)
    rw [norm_smul,Real.norm_of_nonneg hp.le] at h h₀
    have hl := profile_comparison hg ha hp he he' hδ hD (norm_pos_iff.mpr hz) h
    have hx : ‖z‖ < δ := lt_of_mul_lt_mul_left (h.trans_le he) hp.le
    rw [shortProfile,short,ite_eq_left hx,profile]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul h₀ (chord_mul hf hfm hm z) (chord_nonneg _ _)
        ((hw.nonneg _).trans h₀)) (by positivity))
    rw [pow_add] at hl
    unfold price
    linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg D) (chord_nonneg f z))]
  rw [hw.outside _ (le_of_not_gt h),zero_mul,mul_zero]
  exact mul_nonneg (price_nonneg _ _) (mul_nonneg hn (chord_nonneg _ _))

theorem Minorant.transfer (hw : Minorant (leading d g D) D B w)
    (hg : Density d g) (ha : Shape g) (hδ : 0 < δ) (hd : δ ≤ D)
    (hf : MemLp f 2 volume) (hfm : Measurable f)
    (hi : Integrable (shifted (shortProfile d g δ) f) (volume.prod volume)) :
    (∫ z, w z * chord f z) ≤
      price d D * ∫ p, shifted (shortProfile d g δ) f p ∂volume.prod volume := by
  obtain ⟨m,hm,he,he'⟩ := aligned hδ hd
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have aux := hi.integral_prod_left
  simp_rw [integral_chord] at aux
  have hh := integral_mono_of_nonneg (f:=fun z => (m:ℝ)^d *
      (w ((m:ℝ) • z) * chord f ((m:ℝ) • z)))
    (ae_of_all volume fun z => mul_nonneg (by positivity)
      (mul_nonneg (hw.nonneg _) (chord_nonneg _ _)))
    (aux.const_mul (price d D))
    (ae_of_all volume (hw.chord_step hg ha hδ (hδ.trans_le hd) hf hfm hm he he'))
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun z => w z * chord f z) (m:ℝ) (hR:=hp.le),finrank_euclideanSpace_fin,
    smul_eq_mul,mul_inv_cancel_left₀ (by positivity),integral_const_mul] at hh
  rw [integral_prod _ hi]
  simp_rw [integral_chord]
  exact hh

#print axioms Minorant.transfer

end NonLocalLib.Application.P5
