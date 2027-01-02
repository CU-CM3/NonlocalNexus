module

public import NonLocalLib.Application.C9GagliardoChart
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two explicit constants for the physical and potential norms. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric Real
open scoped ENNReal NNReal Classical BigOperators FourierTransform
open E7Fifth.Dissipation E6Continue.Spectral

variable {n : ℕ} {s : ℝ}
local notation "X" => C9.Space n

theorem square_embed (u : Field n) : ‖embed n u‖^2 = ‖u‖^2 := by
  rw [← wave_norm,← real_inner_self_eq_norm_sq (x:=u),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae u] with x hx
  rw [hx,Complex.norm_real,real_inner_self_eq_norm_sq]

theorem preimage_sq {u w : Field n}
    (hw : ∀ᵐ ξ ∂volume, trans n u ξ = bessel s ξ * trans n w ξ) :
    (∫ ξ, (1+freqSq ξ)^s * ‖trans n u ξ‖^2) = ‖w‖^2 := by
  rw [← square_embed w,← (wave_energy (embed n w)).2]
  apply integral_congr_ae
  filter_upwards [hw] with ξ he
  have hp : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  rw [he,norm_mul,mul_pow,bessel,Complex.norm_real,Real.norm_of_nonneg (mask_pos s ξ).le,
    mask_sq,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hp s).ne']
  rfl

variable [NeZero n]

def physicalSq (s : ℝ) (u : Field n) :=
  ‖u‖^2 + coefficient X (2*s) * diss (jumpIndex n s) u

-- claim: C9-t2-2@2
/-- Compare the squared preimage norm with the squared physical norm.
The latter is the L² mass plus the normalized Gagliardo integral. -/
theorem physical_norm (hs : 0 < s) (hl : s < 1) {u w : Field n}
    (hw : ∀ᵐ ξ ∂volume, trans n u ξ = bessel s ξ * trans n w ξ) :
    ‖w‖^2 ≤ physicalSq s u ∧ physicalSq s u ≤ 2 * ‖w‖^2 := by
  let A := fun ξ => (1+freqSq ξ)^s * ‖trans n u ξ‖^2
  let B := fun ξ => (1+freqSq ξ ^ s) * ‖trans n u ξ‖^2
  have hi : Integrable A := bessel_integral ⟨w,hw⟩
  have hj : Integrable B := (besselEquivalent hs hl
    (Lp.stronglyMeasurable (trans n u)).measurable).mp hi
  have hr : BesselRange s u 2 := (range_iff hs u).mpr ⟨w,hw⟩
  have he : (∫ ξ, B ξ) = physicalSq s u := by
    have hh := physical_chart hs hl u
    rw [physicalSq,hh.2 (hh.1.mp hr),← square_embed u,← (wave_energy (embed n u)).2,
      ← integral_add (wave_energy (embed n u)).1 ((fractional_chart hs hl _).mp hr)]
    congr 1
    ext ξ
    simp only [B,add_mul,one_mul,freqSq,fractional,E7Fifth.Dissipation.spectrum]
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*π*‖ξ‖)]
    norm_num
    rfl
  rw [← he,← preimage_sq hw]
  constructor
  · apply integral_mono hi hj
    intro ξ
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa using Real.rpow_add_le_add_rpow zero_le_one
      (by unfold freqSq; positivity : 0 ≤ freqSq ξ) hs.le hl.le
  · rw [← integral_const_mul]
    apply integral_mono hj (hi.const_mul _)
    intro ξ
    dsimp only [B,A]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hp : 0 ≤ freqSq ξ := by unfold freqSq; positivity
    have h₁ := Real.one_le_rpow (show 1 ≤ 1+freqSq ξ by linarith) hs.le
    have h₂ := Real.rpow_le_rpow hp (show freqSq ξ ≤ 1+freqSq ξ by linarith) hs.le
    linarith

#print axioms physical_norm

end NonLocalLib.Application.C9.Dirichlet
