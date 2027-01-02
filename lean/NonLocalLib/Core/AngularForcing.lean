module

public import NonLocalLib.Core.AngularIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first-order forcing criterion for controlled frequency variation. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.Angular
open Set Filter Topology Real Frequency
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {d r R : ℝ} {U V A f : ℝ → E} {P Q : ℝ → F} {G : ℝ → E → F → Prop}

variable {a : ℝ}

def rate (d a : ℝ) := 2*a*(|d-1|+1)

theorem rate_ge (d : ℝ) (ha : 0 < a) : 2*a ≤ rate d a := by
  unfold rate
  nlinarith [mul_nonneg ha.le (abs_nonneg (d-1))]

theorem variation_bound {J W B C : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : a*r ≤ 1/2) (hw : 0 ≤ W) (hb : |B| ≤ a*J) (hc : C ≤ a*W) :
    (d-1)*B + 2*r*C ≤ rate d a * (J+r*(W+B)) := by
  have hj := nonneg_of_mul_nonneg_right ((abs_nonneg B).trans hb) ha
  have hk := rate_ge d ha
  have hk' : 0 ≤ rate d a := by linarith
  have h₁ : (d-1)*B ≤ |d-1| * (a*J) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*r)
  have h₃ : J/2 ≤ J+r*B := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hr.le,
      mul_le_mul_of_nonneg_right hs hj]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hk'
  have h₅ := mul_le_mul_of_nonneg_right hk (mul_nonneg hr.le hw)
  have he : rate d a * (J/2) = |d-1| * (a*J)+a*J := by unfold rate; ring
  nlinarith [mul_nonneg ha.le hj]

structure Controlled (a : ℝ) (U V f : ℝ → E) (r : ℝ) : Prop where
  work : |⟪U r,f r⟫| ≤ a * ⟪U r,V r⟫
  force : ‖f r‖ ≤ a * ‖V r‖

theorem Controlled.work_le (d : ℝ) (h : Controlled a U V f r) (hr : 0 < r) :
    |flux d U f r| ≤ a * flux d U V r := by
  rw [flux,flux,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr d),mul_left_comm a]
  exact mul_le_mul_of_nonneg_left h.work (by positivity)

omit [InnerProductSpace ℝ F] in
theorem Controlled.force_le (d : ℝ) (h : Controlled a U V f r) (ha : 0 < a) (hr : 0 < r) (P : ℝ → F) :
    flux d V f r ≤ a * energy d V P r := by
  rw [flux,energy,mul_left_comm a]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖V r‖ * ‖f r‖ := real_inner_le_norm _ _
    _ ≤ ‖V r‖ * (a * ‖V r‖) := mul_le_mul_of_nonneg_left h.force (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm,← sq]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le

theorem controlled_error (ha : 0 < a) (hs : a*R ≤ 1/2)
    (h : ∀ t ∈ Ioo 0 R, EquationAt d G U V A f P Q t)
    (hc : ∀ t ∈ Ioo 0 R, Controlled a U V f t)
    (hf : Tendsto (flux d U V) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (balance d V P) (𝓝[>] 0) (𝓝 0))
    (hr : r ∈ Ioo 0 R) :
    0 ≤ flux d U V r ∧ error d U V f P r ≤ (rate d a+a)*flux d U V r := by
  let g := fun t => rate d a * (t*flux d U V t) - defect d U V P t
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero,add_zero,sub_zero] using!
      ((hi.mul hf).const_mul (rate d a)).sub (hb.add (hf.const_mul (d-1)))
  have hmono (t : ℝ) (ht : t ∈ Ioo 0 R) : ∃ v, HasDerivAt g v t ∧ 0 ≤ v := by
    have ht' := ht.1
    have h₀ : 0 ≤ energy d V P t := by unfold energy; positivity
    have hh := (mul_le_mul_of_nonneg_left ht.2.le ha.le).trans hs
    have hh' := variation_bound (d:=d) ha ht' hh h₀
      ((hc t ht).work_le d ht') ((hc t ht).force_le d ha ht' P)
    refine ⟨_,(((hasDerivAt_id' t).mul (h t ht).flux_deriv).const_mul (rate d a)).sub
      (h t ht).defect_deriv,?_⟩
    simpa only [one_mul] using sub_nonneg.mpr hh'
  have hh := from_tip hg hmono hr
  have hh' : defect d U V P r / r ≤ rate d a * flux d U V r := by
    rw [div_le_iff₀ hr.1]
    unfold g at hh
    linarith
  have hw := (hc r hr).work_le d hr.1
  refine ⟨nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hw) ha,?_⟩
  rw [error]
  linarith [(abs_le.mp hw).1]

#print axioms controlled_error

end NonLocalLib.Core.Angular
