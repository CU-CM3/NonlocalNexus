module

public import NonLocalLib.Application.P5FixedProbe
public import NonLocalLib.Application.P5ScaledRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · The tested equilibrium at positive horizons

Substitute a compactly supported test into the exact volume equilibrium. The resulting right side does not vary with the shrinking collar.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.LocalLimit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment Horizon Isotropic NonLocalLib.Core.Directional
open scoped ContDiff
variable {d : ℕ} {Ω U : Set (V d)} {ρ g F : ℝ → ℝ} {δ D M t : ℝ}
    {f : V d → V d} {v : V d → ℝ} {a : V d} {u w : H Ω}

def act (g F : ℝ → ℝ) (v : V d → ℝ) (t δ : ℝ) (a x e : V d) :=
  principal g v δ x e a + t * ⟪e,a⟫ * remainderF F v δ x

def rhs (b : H Ω) (v : V d → ℝ) (a : V d) :=
  ∫ x, v x * ⟪b x,a⟫ ∂fieldMeasure Ω

theorem probe_pairing [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g)
    (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hv : ContDiff ℝ ∞ v)
    (hw : Window Ω δ v)
    (a : V d) (t : ℝ)
    (z : State Ω (inset Ω δ) (leading d g δ))
    (y : State Ω (inset Ω δ) (leading d g δ))
    (hy : (J Ω _ _ y : V d → V d) =ᵐ[fieldMeasure Ω] fun x => v x • a)
    (hk : HasCompactSupport v) :
    (∫ x, act g F v t δ a x (J Ω _ _ z x) ∂fieldMeasure Ω) =
      paired (leading d g δ) (J Ω _ _ z) (J Ω _ _ y) +
        t * negativeF (rescale d F δ) (J Ω _ _ z) (J Ω _ _ y) := by
  have : IsFiniteMeasure (fieldMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M,bv⟩ := bounds hv hk
  obtain ⟨hm,hp,hi',_⟩ := unit_moment hg hδ h₁
  let u := J Ω _ _ z
  have hf : Extends u (zeroField Ω u) := by
    have h : Confined Ω u := (ae_restrict_mem hΩ.measurableSet).mono
      (fun _ hx h => (h hx).elim)
    exact ⟨h.incident,fun _ h => indicator_of_notMem h _,
      (Lp.stronglyMeasurable u).measurable.indicator hΩ.measurableSet,
      zeroField_mem hΩ.measurableSet (Subset.refl _) u⟩
  have hs' (r : ℝ) (hr : δ < r) : rescale d F δ r = 0 := by
    rw [rescale,hs _ (by rwa [lt_div_iff₀ hδ,one_mul]),zero_div]
  have hρ (r : ℝ) (hr : δ < r) : leading d g δ r = 0 := by
    rw [leading,rescale,hg.supp _ (by rwa [lt_div_iff₀ hδ,one_mul]),zero_div,zero_div]
  have h := centered_test (w:=J Ω _ _ y) hΩ.measurableSet hw hδ h₁ hm hp hi' hρ
    (hF.rescaled hδ).1 hs' t hf bv (energy_finite hm hp z.val) (energy_finite hm hp y.val) hy
  have h₀ : (fun x => act g F v t δ a x (zeroField Ω u x)) =
      Ω.indicator (fun x => act g F v t δ a x (u x)) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [zeroField,hx]
    simp [zeroField,hx,act,Probe.principal,angle]
  simp_rw [rescaled_row hg hF bv t _ a _ hδ] at h
  change _ = (∫ x, act g F v t δ a x (zeroField Ω u x)) at h
  rw [h₀,integral_indicator hΩ.measurableSet] at h
  exact h.symm

theorem weak_test [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (hpos : ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, 0 < g r)
    (hF : Signed d F) (hs : ∀ r, 1 < r → F r = 0)
    (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hw : Window Ω δ v) (hi : tsupport v ⊆ inset Ω δ)
    (a : V d) (b : H Ω)
    (z : State Ω (inset Ω δ) (leading d g δ))
    (he : VolumeSolution Ω (inset Ω δ) (leading d g δ) (rescale d F δ) t b z) :
    (∫ x, act g F v t δ a x (J Ω _ _ z x) ∂fieldMeasure Ω) = rhs b v a := by
  obtain ⟨y,hy⟩ := test_lift (region_horizon hΩ hb hg hpos hδ h₁) hv hk hi a
  refine (probe_pairing hΩ hb hg hF hs hδ h₁ hv hw a t z y hy hk).trans ?_
  rw [he y,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [hx,real_inner_smul_right]

#print axioms weak_test

end NonLocalLib.Application.P5.LocalLimit
