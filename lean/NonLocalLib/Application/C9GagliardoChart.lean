module

public import NonLocalLib.Application.C9WeightedPreimage
public import NonLocalLib.Application.E7FifthReverse43
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical Gagliardo integral characterizes the real Hilbert Bessel range. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal NNReal Classical BigOperators FourierTransform
open E7Fifth.Dissipation E6Continue.Spectral E6Conservation

variable {n : ℕ} {s t : ℝ}
local notation "X" => C9.Space n

theorem bessel_integral {u : Field n} (hu : Bessel s u) :
    Integrable (fun ξ => (1+freqSq ξ)^s * ‖trans n u ξ‖^2) := by
  obtain ⟨w,h⟩ := hu
  have hw := Lp.memLp (trans n w)
  apply ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw).congr
  filter_upwards [h] with ξ he
  have hp : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  rw [he,norm_mul,mul_pow,bessel,Complex.norm_real,Real.norm_of_nonneg (mask_pos s ξ).le,
    mask_sq,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hp s).ne']

theorem fractional_chart (hs : 0 < s) (hl : s < 1) (u : Field n) :
    BesselRange s u 2 ↔ Integrable (fractional (2*s) (embed n u)) := by
  have he : (fun ξ => (1 + freqSq ξ ^ s) * ‖trans n u ξ‖ ^ 2) =
      spectrum (embed n u) + fractional (2*s) (embed n u) := by
    funext ξ
    simp only [Pi.add_apply,add_mul,one_mul,freqSq,fractional,E7Fifth.Dissipation.spectrum]
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*π*‖ξ‖)]
    norm_num
    rfl
  have h := besselEquivalent hs hl (Lp.stronglyMeasurable (trans n u)).measurable
  rw [he] at h
  have hi := (wave_energy (embed n u)).1
  rw [range_iff hs]
  constructor
  · intro H
    simpa using (h.mp (bessel_integral H)).sub hi
  · intro H
    exact weighted_preimage (h.mpr (hi.add H))

variable [NeZero n]

def jumpIndex (n : ℕ) (s : ℝ) : ℝ := E6Conservation.exponent (Space n) (2*s) - 2

def Gagliardo (s : ℝ) (u : Field n) : Prop :=
  Integrable (diff (jumpIndex n s) u) (pairs X)

-- claim: C9-t2-2@2
/-- The fractional Sobolev criterion in both directions. The coefficient
uses the normalization of the Fourier transform with cycles per unit. -/
theorem physical_chart (hs : 0 < s) (hl : s < 1) (u : Field n) :
    (BesselRange s u 2 ↔ Gagliardo s u) ∧
    (Gagliardo s u → coefficient X (2*s) * diss (jumpIndex n s) u =
      ∫ ξ, fractional (2*s) (embed n u) ξ) := by
  have hσ : 2*s ∈ Ioo (0:ℝ) 2 := ⟨by positivity,by linarith⟩
  have hb : jumpIndex n s + 2 = E6Conservation.exponent X (2*s) := sub_add_cancel _ _
  have hm : Measurable u := (Lp.stronglyMeasurable u).measurable
  have hv : ⇑(embed n u) =ᵐ[volume] complexify (⇑u) := embed_ae u
  have hh (h : Gagliardo s u) : Integrable (fractional (2*s) (embed n u)) := by
    exact (E7Fifth.Entropy.reverse hσ hb hv (Integrable.const_mul h _)).1
  rw [fractional_chart hs hl]
  exact ⟨⟨fun h => (calibrated_jump hσ hb hm hv h).1,hh⟩,
    fun h => (calibrated_jump hσ hb hm hv (hh h)).2⟩

#print axioms bessel_integral
#print axioms fractional_chart
#print axioms physical_chart

end NonLocalLib.Application.C9.Dirichlet
