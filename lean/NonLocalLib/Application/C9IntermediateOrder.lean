module

public import NonLocalLib.Application.C9GagliardoNorm
public import NonLocalLib.Application.C9MorreyRepresentative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The subcritical interval of intermediate exponents and the supercritical representative. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal NNReal Classical BigOperators FourierTransform
open C9.Embedding

variable {n : ℕ} {s t q : ℝ}
local notation "X" => C9.Space n

theorem exponent_between {p q r : ℝ≥0∞} {u : X → ℝ}
    (hp : p ≠ 0) (hr : r ≠ ⊤) (hl : p ≤ q) (hh : q ≤ r)
    (hu : MemLp u p volume) (hv : MemLp u r volume) :
    MemLp u q volume := by
  have hq := lt_of_lt_of_le (pos_iff_ne_zero.mpr hp) hl
  have hq' := lt_of_le_of_lt hh (lt_top_iff_ne_top.mpr hr)
  have hp' := (lt_of_le_of_lt hl hq').ne
  have hr' := (lt_of_lt_of_le hq hh).ne'
  have ha := ENNReal.toReal_mono hq'.ne hl
  have hb := ENNReal.toReal_mono hr hh
  apply (integrable_norm_rpow_iff hu.aestronglyMeasurable hq.ne' hq'.ne).mp
  apply Integrable.mono_nonneg
    ((hu.integrable_norm_rpow hp hp').add (hv.integrable_norm_rpow hr' hr))
    (hu.aestronglyMeasurable.aemeasurable.norm.pow_const _).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  filter_upwards with x
  simp only [Pi.add_apply]
  rcases le_total ‖u x‖ 1 with h|h
  · rcases (norm_nonneg (u x)).eq_or_lt with hz|hz
    · have hpos := ENNReal.toReal_pos hq.ne' hq'.ne
      rw [← hz,Real.zero_rpow hpos.ne']
      positivity
    exact (Real.rpow_le_rpow_of_exponent_ge hz h ha).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h hb).trans
      (le_add_of_nonneg_left (by positivity))

theorem lower_range {u : Field n} (h : BesselRange s u 2) (ht : 0 < t) (hh : t ≤ s) :
    BesselRange t u 2 := by
  obtain ⟨w,rfl⟩ := (image (ht.le.trans hh) u).mp ((range_iff (ht.trans_le hh) u).mp h)
  have he : J n s w = J n t (J n (s-t) w) := by
    rw [← bessel_stack ht.le (sub_nonneg.mpr hh),add_sub_cancel]
  exact (range_iff ht _).2 ((image ht.le _).2 ⟨_,he.symm⟩)

-- claim: C9-t2-2@2
/-- All intermediate exponents, with no finite-volume restriction. -/
theorem intermediate_range [NeZero n] {u : Field n} (h : BesselRange s u 2)
    (ht : 0 < t) (hl : t < 1) (hs : t < s) (hd : t*2 < (n:ℝ))
    (hq : 2 ≤ q) (hq' : q ≤ starP n t 2) :
    BesselRange (s-t) u (ENNReal.ofReal q) := by
  obtain ⟨w,rfl⟩ := (image (ht.trans hs).le u).mp ((range_iff (ht.trans hs) u).mp h)
  have H : BesselRange t (J n t w) 2 := (range_iff ht _).2 ((image ht.le _).2 ⟨w,rfl⟩)
  have h₂ : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  let : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by rw [h₂]; norm_num⟩
  obtain ⟨_,_,h₀⟩ := fractional_sobolev ht hl (by norm_num : (1:ℝ) < 2) hd
  obtain ⟨_,_,hp,_⟩ := h₀ (J n t w) (by rw [h₂]; exact H)
  have hmid := exponent_between (p:=2) (by norm_num) ENNReal.ofReal_ne_top
    (by rw [← h₂]; exact ENNReal.ofReal_le_ofReal hq) (ENNReal.ofReal_le_ofReal hq')
    (Lp.memLp (J n t w)) hp
  refine ⟨J n t w,hmid,?_⟩
  have hpos := sub_pos.mpr hs
  have he : J n s w = J n (s-t) (J n t w) := by
    rw [← bessel_stack hpos.le ht.le,sub_add_cancel]
  rw [he,← Gop_eq n hpos]
  exact Gop_ae hpos _ _

theorem strict_morrey [NeZero n] (hs : 0 < s) (hl : s < 1) (hd : (n:ℝ) < s*2)
    (u : Field n) (hu : BesselRange s u 2) :
    ∃ (v : X → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous v ∧ v =ᵐ[volume] u ∧
      ∀ x y, |v x-v y| ≤ C*‖x-y‖^(s-n/2) := by
  have h₂ : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  let : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by rw [h₂]; norm_num⟩
  obtain ⟨M,hM,h⟩ := Morrey.fractional_morrey hs hl (by norm_num : (1:ℝ) < 2) hd
  obtain ⟨z,v,_,hc,he,hv⟩ := h u (by rw [h₂]; exact hu)
  refine ⟨v,M*‖z.snd‖,by positivity,hc,he,?_⟩
  intro x y
  rw [mul_right_comm]
  exact hv x y

#print axioms exponent_between
#print axioms intermediate_range
#print axioms strict_morrey

end NonLocalLib.Application.C9.Dirichlet
