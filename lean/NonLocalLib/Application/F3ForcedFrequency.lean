module

public import NonLocalLib.Core.AngularForcing
public import NonLocalLib.Application.F3
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The power floor and the corrected frequency from a forced angular equation. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F3.Forcing
open NonLocalLib.Core.Angular NonLocalLib.Core.Frequency
open Set Filter Topology Real
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {d r R : ℝ} {U V A f : ℝ → E} {P Q : ℝ → F} {G : ℝ → E → F → Prop}

-- claim: F3-t3-1@2
/-- Produce the monotone representative across the floor without
assuming any derivative inequality on the frequency or flux.
Only the forcing, the tip limits and test admissibility enter. -/
theorem corrected_floor {a C : ℝ} (hd : 0 ≤ d) (ha : 0 < a)
    (hc : 2*(rate d a + a) ≤ C) (hr : C*R ≤ 1)
    (h : ∀ t ∈ Ioo 0 R, EquationAt d G U V A f P Q t)
    (hw : ∀ t ∈ Ioo 0 R, Controlled a U V f t)
    (hf : Tendsto (flux d U V) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (balance d V P) (𝓝[>] 0) (𝓝 0)) :
    ∃ Φ : ℝ → ℝ, MonotoneOn Φ (Ioo 0 R) ∧
      ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (envelope d 4 (mass d U)) r →
        Φ r = (r+C*r^2) * deriv (fun t => Real.log (max (mass d U t) (t^(d+4)))) r := by
  have hk := rate_ge d ha
  apply modifiedFrequency (D:=flux d U V) (e:=error d U V f P)
    (U:=scaled d U) (V:=scaled d V) hd (by linarith : 0 ≤ rate d a+a) hc hr
  · intro r hr'
    exact (h r hr').mass_deriv.continuousAt.continuousWithinAt
  intro r hr' hm
  have hR := lt_trans hr'.1 hr'.2
  have hs : a*R ≤ 1/2 := by
    have hc' : 2*a ≤ C := by linarith
    linarith [mul_le_mul_of_nonneg_right hc' hR.le]
  exact ⟨(h r hr').radial ((Real.rpow_pos_of_pos hr'.1 _).trans_le hm),
    controlled_error ha hs h hw hf hb hr'⟩

#print axioms corrected_floor

end NonLocalLib.Application.F3.Forcing
