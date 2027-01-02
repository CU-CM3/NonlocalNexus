module

public import NonLocalLib.Core.AngularIdentities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Almgren frequency in a strong polar realization of the weighted mixed problem. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Weighted
open NonLocalLib.Core.Angular NonLocalLib.Core.Frequency
open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {d r R : ℝ} {U V A f : ℝ → E} {P Q : ℝ → F} {G : ℝ → E → F → Prop}

def bulk (d : ℝ) (V : ℝ → E) (P : ℝ → F) (r : ℝ) :=
  ∫ t in (0:ℝ)..r, energy d V P t

-- claim: F2-t6-1@2
/-- The two tip limits remove constants of integration in the energy
and radial variation identities. -/
theorem polar_balance (h : ∀ r ∈ Ioo 0 R, EquationAt d G U V A 0 P Q r)
    (hf : Tendsto (flux d U V) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (balance d V P) (𝓝[>] 0) (𝓝 0))
    (hi : ∀ r ∈ Ioo 0 R, IntervalIntegrable (energy d V P) volume 0 r)
    (hr : r ∈ Ioo 0 R) : bulk d V P r = flux d U V r ∧ defect d U V P r = 0 := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (flux d U V) (energy d V P t) t := by
    have hz : flux d U 0 t = 0 := by simp [flux]
    simpa only [hz,add_zero] using (h t ht).flux_deriv
  have hz (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt (defect d U V P) 0 t := by
    simpa [flux] using (h t ht).defect_deriv
  have hlim : Tendsto (defect d U V P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using! hb.add (hf.const_mul (d-1))
  constructor
  · have hm := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
      (fun t ht => hd t ⟨ht.1,ht.2.trans hr.2⟩) (hi r hr) hf
      ((hd r hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rwa [sub_zero] at hm
  apply le_antisymm
  · have hj := from_tip (by simpa using hlim.neg :
        Tendsto (fun x => -defect d U V P x) (𝓝[>] 0) (𝓝 0))
      (fun t ht => ⟨_,(hz t ht).neg,by simp⟩) hr
    simpa using hj
  exact from_tip hlim (fun t ht => ⟨_,hz t ht,le_rfl⟩) hr

-- claim: F2-t6-1@2
/-- The bulk integral defines the numerator. The power law is stated
for the unscaled angular trace at every pair of positive radii. -/
theorem almgren (h : ∀ r ∈ Ioo 0 R, EquationAt d G U V A 0 P Q r)
    (hf : Tendsto (flux d U V) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (balance d V P) (𝓝[>] 0) (𝓝 0))
    (hi : ∀ r ∈ Ioo 0 R, IntervalIntegrable (energy d V P) volume 0 r)
    (hp : ∀ r ∈ Ioo 0 R, U r ≠ 0) :
    MonotoneOn (ratio (mass d U) (bulk d V P)) (Ioo 0 R) ∧
    ∀ c : ℝ, EqOn (ratio (mass d U) (bulk d V P)) (fun _ => c) (Ioo 0 R) ↔
      ∀ x ∈ Ioo 0 R, ∀ y ∈ Ioo 0 R, y^(-c) • U y = x^(-c) • U x := by
  have had (t : ℝ) (ht : t ∈ Ioo 0 R) :
      RadialAt d (mass d U) (flux d U V) 0 (scaled d U) (scaled d V) t := by
    have hm : 0 < mass d U t := mul_pos (Real.rpow_pos_of_pos ht.1 _)
      (pow_pos (norm_pos_iff.mpr (hp t ht)) _)
    have hj := (h t ht).radial hm
    refine ⟨ht.1,hm,hj.mass,hj.flux,hj.dMass,?_⟩
    have hz : error d U V 0 P t = 0 := by
      rw [error,(polar_balance h hf hb hi ht).2]
      simp [flux]
    simpa only [hz,Pi.zero_apply] using hj.dFlux
  have he : EqOn (ratio (mass d U) (bulk d V P)) (ratio (mass d U) (flux d U V))
      (Ioo 0 R) := by
    intro t ht
    rw [ratio,ratio,(polar_balance h hf hb hi ht).1]
  constructor
  · intro x hx y hy hxy
    rw [he hx,he hy]
    exact monotone had hx hy hxy
  intro c
  have hc (t : ℝ) (ht : t ∈ Ioo 0 R) :
      t^(-(c+d/2)) • scaled d U t = t^(-c) • U t := by
    rw [scaled,smul_smul,← Real.rpow_add ht.1,show -(c+d/2)+d/2 = -c by ring]
  have hh := constant_iff_homogeneous (c:=c) had (fun t ht => (h t ht).scaled_deriv)
  constructor
  · intro H x hx y hy
    rw [← hc x hx,← hc y hy]
    exact hh.mp (he.symm.trans H) x hx y hy
  intro H
  apply he.trans
  apply hh.mpr
  intro x hx y hy
  rw [hc y hy,hc x hx,H x hx y hy]

#print axioms polar_balance
#print axioms almgren

end NonLocalLib.Application.F2.Weighted
