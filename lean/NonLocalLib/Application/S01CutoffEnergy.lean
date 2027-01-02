module

public import NonLocalLib.Application.S01DiscreteLimit
public import NonLocalLib.Core.JumpFormSupport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · increasing height and distance cutoffs

The observation map represents the pivot space with the exterior volume
constraint. A distance cutoff of an antitone radial kernel is a height
cutoff at the value of the kernel at that distance. The value on the
diagonal does not affect any difference.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open MeasureTheory JumpForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {B : Family H} {c : ℝ} {f : StrongDual ℝ H} {J : H →L[ℝ] Space μ}
    {K : X × X → ℝ} {a : ℕ → ℝ}
local notation "ν" => μ.prod μ

/-- The cap in (2.7), with an arbitrary increasing sequence of heights. -/
def clip (K : X × X → ℝ) (a : ℕ → ℝ) (n : ℕ) (z : X × X) := min (K z) (a n)

structure Capped (J : H →L[ℝ] Space μ) (K : X × X → ℝ)
    (a : ℕ → ℝ) (B : Family H) (c : ℝ) : Prop where
  meas : Measurable K
  positive : ∀ z, 0 ≤ K z
  height : ∀ n, 0 ≤ a n
  mono : Monotone a
  growth : Tendsto a atTop atTop
  repr : ∀ n x y, B n x y = form (clip K a n) (J x) (J y)
  pos : 0 < c
  first : ∀ x, c * ‖x‖ ^ 2 ≤ B 0 x x

omit [IsFiniteMeasure μ] in
theorem Capped.nn (p : Capped J K a B c) (n : ℕ) (z : X × X) :
    0 ≤ clip K a n z := le_min (p.positive z) (p.height n)

omit [IsFiniteMeasure μ] in
theorem Capped.meas_cut (p : Capped J K a B c) (n : ℕ) :
    Measurable (clip K a n) := p.meas.min measurable_const

omit [IsFiniteMeasure μ] in
theorem Capped.cut (p : Capped J K a B c) (z : X × X) :
    ∀ᶠ n in atTop, clip K a n z = K z := by
  filter_upwards [p.growth.eventually (eventually_ge_atTop (K z))] with n hn
  exact min_eq_left hn

omit [IsFiniteMeasure μ] in
theorem Capped.diag (p : Capped J K a B c) (n : ℕ) (u : H) :
    B n u u = energy (clip K a n) (J u) := by
  rw [p.repr]
  simp only [form, energy, product, integrand, sq]

theorem Capped.integrable (p : Capped J K a B c) (n : ℕ) (u : Space μ) :
    Integrable (integrand (clip K a n) u) ν := by
  have m := (Lp.stronglyMeasurable u).measurable
  have sq := (memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have g := ((sq.comp_fst μ).add (sq.comp_snd μ)).const_mul (2 * a n)
  refine g.mono_nonneg ((((m.comp measurable_fst).sub (m.comp measurable_snd)).pow_const
    (2 : ℕ)).mul (p.meas_cut n)).aestronglyMeasurable
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (p.nn _ _)) ?_
  filter_upwards with z
  apply (mul_le_mul_of_nonneg_left (min_le_right (K z) (a n))
    (sq_nonneg (u z.1 - u z.2))).trans
  simp only [Pi.add_apply]
  nlinarith only [mul_nonneg (p.height n) (sq_nonneg (u z.1 + u z.2))]

theorem Capped.rise (p : Capped J K a B c) : Increasing B c := by
  have mono (u : H) : Monotone (fun n => B n u u) := by
    intro n m h
    simp only [p.diag, energy]
    exact integral_mono (p.integrable _ _) (p.integrable _ _) fun z =>
      mul_le_mul_of_nonneg_left (min_le_min le_rfl (p.mono h)) (sq_nonneg _)
  refine ⟨p.pos, ?_, fun n u => (p.first u).trans (mono u (Nat.zero_le n)), mono⟩
  intro n x y
  rw [p.repr, p.repr]
  apply integral_congr_ae
  filter_upwards with z
  unfold product
  rw [mul_comm ((J x) z.1 - (J x) z.2)]

theorem Capped.finite (p : Capped J K a B c) (u : H) :
    Finite B u ↔ Integrable (integrand K (J u)) ν := by
  constructor
  · rintro ⟨R, b⟩
    let G (n : ℕ) (z : X × X) := ENNReal.ofReal (integrand (clip K a n) (J u) z)
    have m := (Lp.stronglyMeasurable (J u)).measurable
    have j := ((m.comp measurable_fst).sub (m.comp measurable_snd)).pow_const (2 : ℕ)
    refine ⟨(j.mul p.meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun z => mul_nonneg (sq_nonneg _) (p.positive z))).mpr ?_⟩
    have me (n : ℕ) : Measurable (G n) := (j.mul (p.meas_cut n)).ennreal_ofReal
    have mono : Monotone G := fun _ _ e z =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_min le_rfl (p.mono e))
        (sq_nonneg _))
    have bound (n : ℕ) : (∫⁻ z, G n z ∂ν) ≤ ENNReal.ofReal R := by
      have bn := b n
      rw [p.diag, energy] at bn
      unfold G
      rw [← ofReal_integral_eq_lintegral_ofReal (p.integrable _ _)
        (.of_forall fun z => mul_nonneg (sq_nonneg _) (p.nn n z))]
      exact ENNReal.ofReal_le_ofReal bn
    apply lt_of_le_of_lt _ (show ENNReal.ofReal R < ⊤ from ENNReal.ofReal_lt_top)
    apply le_trans _ ((lintegral_iSup (μ := ν) me mono).trans_le (iSup_le bound))
    apply lintegral_mono
    intro z
    obtain ⟨n, e⟩ := (p.cut z).exists
    apply le_iSup_of_le n
    simp only [G, integrand, e, le_refl]
  · intro hu
    refine ⟨energy K (J u), fun n => ?_⟩
    rw [p.diag]
    exact integral_mono (p.integrable _ _) hu fun z =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)

/-- The equation with the original two-point integral. -/
def Physical (J : H →L[ℝ] Space μ) (K : X × X → ℝ) (f : StrongDual ℝ H) (u : H) :=
  Integrable (integrand K (J u)) ν ∧
    ∀ v : H, Integrable (integrand K (J v)) ν → form K (J u) (J v) = f v

theorem Capped.pair_limit (p : Capped J K a B c) {u v : H}
    (hu : Finite B u) (hv : Finite B v) :
    Tendsto (fun n => B n u v) atTop (𝓝 (form K (J u) (J v))) := by
  have U : J u ∈ domain μ univ K := ⟨by simp, (p.finite _).mp hu⟩
  have V : J v ∈ domain μ univ K := ⟨by simp, (p.finite _).mp hv⟩
  have int := pairing p.meas p.positive U V
  simp_rw [p.repr, form]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖product K (J u) (J v) z‖)
  · intro n
    exact (pairing (p.meas_cut n) (p.nn n) (Ω := univ)
      ⟨by simp, p.integrable n (J u)⟩ ⟨by simp, p.integrable n (J v)⟩).aestronglyMeasurable
  · exact int.norm
  · intro n
    filter_upwards with z
    simp only [product, norm_mul, Real.norm_of_nonneg (p.nn n z),
      Real.norm_of_nonneg (p.positive z)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [p.cut z] with n e
    simp only [product, e]

theorem Capped.identify (p : Capped J K a B c) {u : H} :
    LimitEquation B f u ↔ Physical J K f u := by
  constructor
  · intro h
    refine ⟨(p.finite _).mp h.1, ?_⟩
    intro v hv
    have he := (p.finite _).mpr hv
    exact tendsto_nhds_unique (p.pair_limit h.1 he) (h.2 v he)
  · intro h
    have he := (p.finite _).mpr h.1
    refine ⟨he, ?_⟩
    intro v hv
    rw [← h.2 v ((p.finite _).mp hv)]
    exact p.pair_limit he hv

end NonLocalLib.Application.S01
