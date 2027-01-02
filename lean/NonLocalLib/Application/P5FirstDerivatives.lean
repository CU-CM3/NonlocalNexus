module

public import NonLocalLib.Application.P5Transverse
public import NonLocalLib.Application.P5RayControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P5 · First derivatives of the limit of zero extensions

Mengesha and Du (2014), proof of Theorem 5.4. The transverse
estimate bounds a full scalar energy for each unit reading. Apply
the difference quotient criterion on the whole space, which continues
to test the field across the shrinking boundary layer.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Directional

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace Probe BondHistory RadialMoment BoundedAverage
variable {d : ℕ} {Ω U : Set (V d)} {ρ g : ℝ → ℝ} {δ D R a c : ℝ}
    {f : V d → V d} {w : V d → ℝ}

variable {u v : H Ω} {k : V d → V d} {L : ℝ}

theorem mass_reading (hΩ : MeasurableSet Ω) (hf : Extends u f)
    {e : V d} (he : ‖e‖ ≤ 1) : BondScale.mass (component f e) ≤ ‖u‖^2 := by
  rw [← hf.norm_eq hΩ]
  apply integral_mono (component_sq hf.square hf.meas e).finite
    ((memLp_two_iff_integrable_sq_norm hf.square.aestronglyMeasurable).mp hf.square)
  intro x
  have h := (abs_real_inner_le_norm (f x) e).trans
    (mul_le_of_le_one_right (norm_nonneg _) he)
  simpa only [component,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem reading_distance (hΩ : MeasurableSet Ω) (hf : Extends u f) (hk : Extends v k)
    {e : V d} (he : ‖e‖ ≤ 1) :
    dist (component_sq hf.square hf.meas e).asLp
      (component_sq hk.square hk.meas e).asLp ≤ dist u v := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [BondScale.dist_sq,dist_eq_norm]
  simpa only [BondScale.mass,component,Pi.sub_apply,inner_sub_left] using
    mass_reading hΩ (hf.difference hk) he

theorem from_collar (hΩ : IsOpen Ω) (hg : Density d g) (hs : Shape g)
    (ha : a ∈ Ioo (0:ℝ) 1) (hc : c = g a / a^2) (hp : 0 < c)
    (hu : Budget Ω g δ L u) :
    ∃ f, Extends u f ∧ ∀ e : V d, ‖e‖ ≤ 1 →
      BondScale.FiniteEnergy univ (component f e) indicatorProfile (radius a δ) ∧
      BondScale.energy univ (component f e) indicatorProfile (radius a δ) ≤
        48*(factor d a c * L) := by
  obtain ⟨ho,hc',ht⟩ := inset_geometry Ω hu.pos
  have hsub := subset_closure.trans hc'
  let f := zeroField (inset Ω δ) u
  have he : Extends u f := by
    refine ⟨hu.collar.incident,fun x hx => indicator_of_notMem (fun h' => hx (hsub h')) _,
      (Lp.stronglyMeasurable u).measurable.indicator ho.measurableSet,
      zeroField_mem ho.measurableSet hsub u⟩
  have hn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ leading d g δ r :=
    div_nonneg (div_nonneg (hg.pos _ (div_nonneg hr hu.pos.le))
      (pow_nonneg hu.pos.le _)) (sq_nonneg r)
  obtain ⟨hi',hb⟩ := hu.collar.shifted_control hΩ.measurableSet ht hn hu.finite
  obtain ⟨hi,hb'⟩ := ray_control hg hs ha hc hp hu.pos he.meas hi' (hb.trans hu.bound)
  have hR : 0 < radius a δ := div_pos (mul_pos ha.1 hu.pos) (by norm_num)
  refine ⟨f,he,fun e h => scalar_energy he.square he.meas hR hi h ?_⟩
  exact hb'.trans_eq (by ring)

/-- Existence of each weak derivative for each unit component of
the zero extension. The test integrals are over the entire space. -/
def Regular (u : H Ω) :=
  ∀ e : V d, ‖e‖ ≤ 1 → ∃ j : Lp ℝ 2 (volume : Measure (V d)),
    (∀ᵐ x ∂volume, j x = ⟪zeroField Ω u x,e⟫) ∧ BondScale.FirstOrder univ j

-- claim: P5-result-7@2
/-- The zero extension of every strong cluster point is in whole-space
H¹, component by component. The proof derives a scalar energy bound
from longitudinal bonds, without assuming control of transverse shifts. -/
theorem limit_regular (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : Density d g) (hs : Shape g) (ha : a ∈ Ioo (0:ℝ) 1)
    (hp : 0 < g a) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (y : ℕ → H Ω) (hy : ∀ n, Budget Ω g (r n) L (y n))
    {M : ℝ} (hM : ∀ n, ‖y n‖ ≤ M) (hlim : Tendsto y atTop (𝓝 u)) :
    Regular u := by
  have hu : Extends u (zeroField Ω u) := by
    have hi : Confined Ω u := (ae_restrict_mem hΩ.measurableSet).mono
      (fun _ hx h => (h hx).elim)
    exact ⟨hi.incident,fun _ h => indicator_of_notMem h _,
      (Lp.stronglyMeasurable u).measurable.indicator hΩ.measurableSet,
      zeroField_mem hΩ.measurableSet (Subset.refl _) u⟩
  have ha₀ := ha.1
  have hc : 0 < g a / a^2 := by positivity
  choose f hf hE using fun n => from_collar hΩ hg hs ha rfl hc (hy n)
  intro e he
  let m := component_sq hu.square hu.meas e
  let sq (n : ℕ) := component_sq (hf n).square (hf n).meas e
  have ht : Tendsto (fun n => (sq n).asLp) atTop (𝓝 m.asLp) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
    exact lt_of_le_of_lt (reading_distance hΩ.measurableSet (hf n) hu he) hn
  have hz (n : ℕ) (x : V d) (hx : x ∉ Ω) : component (f n) e x = 0 := by
    rw [component,(hf n).out x hx,inner_zero_left]
  have hmass n := (mass_reading hΩ.measurableSet (hf n) he).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2)
  have hR n : 0 < radius a (r n) := div_pos (mul_pos ha.1 (hy n).pos) (by norm_num)
  have ht' : Tendsto (fun n => radius a (r n)) atTop (𝓝 0) := by
    simpa only [radius,mul_zero,zero_div] using (hr.const_mul a).div_const 4
  exact ⟨m.asLp,m.coe_asLp,BondScale.first_order sq ht hb.measure_lt_top.ne hz hmass hR ht'
    isOpen_univ convex_univ indicator_core (fun n => (hE n e he).1) (fun n => (hE n e he).2)⟩

#print axioms limit_regular

end NonLocalLib.Application.P5.Directional
