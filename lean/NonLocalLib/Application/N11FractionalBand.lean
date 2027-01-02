module

public import NonLocalLib.Application.N11FractionalRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scaling the actual negative fractional power of a squared distance. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.FractionalRule
open MeasureTheory Filter Finset Real
open NonLocalLib.Core.PowerTail

variable {X : Type*} [MeasurableSpace X] {L H : ℝ}

def midpoint (L H : ℝ) := (H+L)/2
def spread (L H : ℝ) := (H-L)/(H+L)
def radius (L H : ℝ) := (1+spread L H)/2
def ratio (L H : ℝ) := spread L H / radius L H
def center (L H : ℝ) (D : X → ℝ) (x : X) := D x / midpoint L H - 1

theorem band (hl : 0 < L) (hh : L ≤ H) :
    0 < midpoint L H ∧ 0 < radius L H ∧ radius L H < 1 ∧
      0 ≤ ratio L H ∧ ratio L H < 1 ∧
      radius L H * ratio L H = spread L H := by
  have hp : 0 < H+L := by linarith
  have hn : 0 ≤ spread L H := div_nonneg (sub_nonneg.mpr hh) hp.le
  have hu : spread L H < 1 := (div_lt_one hp).mpr (by linarith)
  have hr : 0 < radius L H := by unfold radius; positivity
  refine ⟨by unfold midpoint; positivity,hr,by unfold radius; linarith,
    div_nonneg hn hr.le,(div_lt_one hr).mpr ?_,mul_div_cancel₀ _ hr.ne'⟩
  unfold radius
  linarith

omit [MeasurableSpace X] in
theorem centered {D : X → ℝ} (hl : 0 < L) (hh : L ≤ H) {x : X} (h : L ≤ D x ∧ D x ≤ H) :
    |center L H D x| ≤ radius L H * ratio L H := by
  rw [(band hl hh).2.2.2.2.2]
  have hp : 0 < H+L := by linarith
  have he : center L H D x = (2*D x-(H+L))/(H+L) := by
    unfold center midpoint
    field_simp
  rw [he,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hp.le

structure Panel (X : Type*) [MeasurableSpace X] where
  left : Measure X
  right : Measure X
  exactLaw : IsProbabilityMeasure left
  ruleLaw : IsProbabilityMeasure right
  w : X → ℝ
  D : X → ℝ
  lo : ℝ
  hi : ℝ
  k : ℕ
  pos : 0 < lo
  bounds : lo ≤ hi
  hw : Measurable w
  hD : Measurable D
  domain : ∀ᵐ x ∂left, |w x| ≤ 1 ∧ lo ≤ D x ∧ D x ≤ hi
  samples : ∀ᵐ x ∂right, |w x| ≤ 1 ∧ lo ≤ D x ∧ D x ≤ hi
  moments : ∀ i < 2*k, (∫ x, w x * center lo hi D x ^ i ∂left) =
    ∫ x, w x * center lo hi D x ^ i ∂right

def Panel.value (P : Panel X) (s : ℝ) (μ : Measure X) :=
  ∫ x, P.w x * (P.D x)^(-(1+s)) ∂μ

def Panel.error (P : Panel X) (s : ℝ) :=
  P.value s P.left - P.value s P.right

def Panel.cost (P : Panel X) (s : ℝ) :=
  (midpoint P.lo P.hi)^(-(1+s)) *
    (2 * majorant (-(1+s)) (radius P.lo P.hi) * ratio P.lo P.hi ^ (2*P.k))

theorem Panel.decompose (P : Panel X) (s : ℝ) (μ : Measure X) (hp : ∀ᵐ x ∂μ, 0 ≤ P.D x) :
    P.value s μ = (midpoint P.lo P.hi)^(-(1+s)) *
      ∫ x, kernel (-(1+s)) P.w (center P.lo P.hi P.D) x ∂μ := by
  have hm := (band P.pos P.bounds).1
  rw [Panel.value,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  have hD : P.D x = midpoint P.lo P.hi * (1+center P.lo P.hi P.D x) := by
    unfold center
    rw [add_sub_cancel, mul_div_cancel₀ _ hm.ne']
  rw [kernel,← mul_assoc, mul_comm _ (P.w x),mul_assoc]
  have he := congrArg (fun y : ℝ => y ^ (-(1+s))) hD
  have hq : 0 ≤ 1+center P.lo P.hi P.D x := by
    unfold center
    rw [add_sub_cancel]
    exact div_nonneg hx hm.le
  rw [Real.mul_rpow hm.le hq] at he
  rw [he]

-- claim: N11-t9@2
/-- The moments involve the actual signed amplitude and centered squared
distance. The geometric ratio is computed from the positive distance band. -/
theorem Panel.estimate (P : Panel X) (s : ℝ) :
    0 ≤ ratio P.lo P.hi ∧ ratio P.lo P.hi < 1 ∧ |P.error s| ≤ P.cost s := by
  let := P.exactLaw
  let := P.ruleLaw
  obtain ⟨hm,hr,hr',hq,hq',_⟩ := band P.pos P.bounds
  have hz : Measurable (center P.lo P.hi P.D) :=
    (P.hD.div_const _).sub measurable_const
  have h : Rule P.left P.right P.w (center P.lo P.hi P.D)
      (radius P.lo P.hi) (ratio P.lo P.hi) P.k :=
    ⟨hr.le,hr',hq,hq',⟨P.hw,hz,P.domain.mono fun _ h => ⟨h.1,centered P.pos P.bounds h.2⟩⟩,
      ⟨P.hw,hz,P.samples.mono fun _ h => ⟨h.1,centered P.pos P.bounds h.2⟩⟩,P.moments⟩
  refine ⟨hq,hq',?_⟩
  have hp := Real.rpow_nonneg hm.le (-(1+s))
  rw [Panel.error,P.decompose s P.left (P.domain.mono fun _ h => P.pos.le.trans h.2.1),
    P.decompose s P.right (P.samples.mono fun _ h => P.pos.le.trans h.2.1),
    ← mul_sub,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (power_error h _) hp

namespace Panel
#print axioms estimate
end Panel

end NonLocalLib.Application.N11.FractionalRule
