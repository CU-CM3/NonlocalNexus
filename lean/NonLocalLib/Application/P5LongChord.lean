module

public import NonLocalLib.Application.P5UniformResponse
public import NonLocalLib.Core.BondScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · Controlling longer projected chords

For a collinear chain the projected shift can be estimated by a
scalar shift. Dilating by the first integer above D/δ matches
the small horizon to a fixed comparison radius D with bounded loss.
The monotonicity here is on the original projected kernel.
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

def chord (f : V d → V d) (z : V d) :=
  ∫ x, ⟪f (x+z) - f x,axis z⟫ ^ 2

theorem chord_nonneg (f : V d → V d) (z : V d) : 0 ≤ chord f z :=
  integral_nonneg fun _ => sq_nonneg _

theorem chord_mul (hf : MemLp f 2 volume) (hfm : Measurable f)
    {m : ℕ} (hm : 0 < m) (z : V d) :
    chord f ((m:ℝ) • z) ≤ (m:ℝ)^2 * chord f z := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha : axis ((m:ℝ) • z) = axis z := by
    rw [axis,axis,norm_smul,Real.norm_of_nonneg hp.le,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  have hi : BondScale.Square (fun x => ⟪f x,axis z⟫) :=
    ⟨hfm.inner measurable_const,(hf.inner_const (axis z)).integrable_sq⟩
  have h := BondScale.shift_mul hi MeasurableSet.univ convex_univ hm z
  simp only [BondScale.shift,BondScale.increment,mem_univ,and_self,↓reduceIte,
    ← Nat.cast_smul_eq_nsmul ℝ m] at h
  simpa only [chord,ha,inner_sub_left] using h

def Shape (g : ℝ → ℝ) := AntitoneOn (fun r => g r / r^2) (Ioo 0 1)

theorem leading_scaled (d : ℕ) (g : ℝ → ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    leading d g δ r = (g (r/δ)/(r/δ)^2) / δ^(d+2) := by
  rw [leading,rescale,pow_add]
  field_simp

theorem aligned {D δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ D) :
    ∃ m : ℕ, 0 < m ∧ D ≤ m*δ ∧ (m:ℝ)*δ ≤ 2*D := by
  have hp := div_pos (hδ.trans_le hd) hδ
  refine ⟨⌈D/δ⌉₊,Nat.ceil_pos.mpr hp,(div_le_iff₀ hδ).mp (Nat.le_ceil _),?_⟩
  have h := (le_div_iff₀ hδ).mp
    (show (⌈D/δ⌉₊:ℝ) ≤ (2*D)/δ by
      apply le_trans (Nat.ceil_lt_add_one hp.le).le
      rw [le_div_iff₀ hδ,add_mul,div_mul_cancel₀ _ hδ.ne']
      linarith)
  exact h

theorem profile_comparison (hg : Density d g) (ha : Shape g)
    {m : ℝ} (hp : 0 < m) (he : D ≤ m*δ) (he' : m*δ ≤ 2*D)
    (hδ : 0 < δ) (hD : 0 < D) {r : ℝ} (hr : 0 < r) (hl : m*r < D) :
    m^(d+2) * leading d g D (m*r) ≤ 2^(d+2) * leading d g δ r := by
  have h₀ : 0 < r/δ := div_pos hr hδ
  have h₁ : m*r/D < 1 := (div_lt_one hD).mpr hl
  have h₂ : r/δ ≤ m*r/D := by
    rw [div_le_div_iff₀ hδ hD]
    linarith only [mul_le_mul_of_nonneg_left he hr.le]
  have h₃ := ha ⟨h₀,h₂.trans_lt h₁⟩ ⟨h₀.trans_le h₂,h₁⟩ h₂
  rw [leading_scaled d g (mul_pos hp hr) hD,leading_scaled d g hr hδ]
  calc
    _ ≤ m^(d+2) * ((g (r/δ)/(r/δ)^2) / D^(d+2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₃ (by positivity)) (by positivity)
    _ ≤ _ := by
      have hn := div_nonneg (hg.pos _ h₀.le) (sq_nonneg (r/δ))
      rw [← mul_div_assoc,← mul_div_assoc (2^(d+2):ℝ),div_le_div_iff₀ (by positivity) (by positivity)]
      have hz := pow_le_pow_left₀ (mul_nonneg hp.le hδ.le) he' (d+2)
      rw [mul_pow,mul_pow] at hz
      linarith only [mul_le_mul_of_nonneg_right hz hn]

#print axioms chord_mul
#print axioms profile_comparison

end NonLocalLib.Application.P5
