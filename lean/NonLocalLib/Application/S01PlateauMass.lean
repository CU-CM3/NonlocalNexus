module

public import NonLocalLib.Application.S01CutoffEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · a second-moment bound for the plateau in (3.14)

Write R for the reciprocal cutoff distance. Inside the small ball we use
its volume and the height bound. On the complement the second moment
controls the whole mass at cost R². This cruder exponent suffices for
first-order approximation on a dense class of Lipschitz tests.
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
variable {ρ : X × X → ℝ} {R : ℕ → ℝ} {d : ℕ} {A D : ℝ}

/-- Product-measure volume control and height at the reciprocal radius. -/
structure Scale (μ : Measure X) (ρ : X × X → ℝ) (a R : ℕ → ℝ)
    (d : ℕ) (A D : ℝ) : Prop where
  meas : Measurable ρ
  pos : ∀ n, 0 < R n
  height : ∀ n, a n ≤ A * R n ^ (d + 2)
  upper : 0 ≤ A
  volume : ∀ n, (μ.prod μ).real {z | ρ z < (R n)⁻¹} * R n ^ d ≤ D

theorem plateau {γ : ℝ → ℝ} (dec : AntitoneOn γ (Ioi 0)) {r N : ℝ}
    (hr : 0 < r) (hn : 0 < N) :
    min (γ r) (γ N⁻¹) = if N⁻¹ ≤ r then γ r else γ N⁻¹ := by
  split
  · exact min_eq_left (dec (inv_pos.mpr hn) hr ‹_›)
  · exact min_eq_right (dec hr (inv_pos.mpr hn) (le_of_not_ge ‹_›))

def moment (ρ K : X × X → ℝ) (z : X × X) := ρ z ^ 2 * K z

theorem Capped.mass (p : Capped J K a B c) (sc : Scale μ ρ a R d A D)
    (m : Integrable (moment ρ K) ν) (n : ℕ) :
    Integrable (clip K a n) ν ∧
    (∫ z, clip K a n z ∂ν) ≤ (D * A + ∫ z, moment ρ K z ∂ν) * R n ^ 2 := by
  let S := {z | ρ z < (R n)⁻¹}
  have hs : MeasurableSet S := measurableSet_lt sc.meas measurable_const
  let I := S.indicator (fun _ => a n)
  have ii : Integrable I ν := (integrable_const _).indicator hs
  have maj := ii.add (m.const_mul (R n ^ 2))
  have bound : clip K a n ≤ᵐ[ν] I + fun z => R n ^ 2 * moment ρ K z := by
    filter_upwards with z
    simp only [Pi.add_apply, I]
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (p.positive z))))
    · rw [indicator_of_notMem h, zero_add]
      have ge : (R n)⁻¹ ≤ ρ z := le_of_not_gt h
      have he : 1 ≤ R n * ρ z := by
        rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ (sc.pos n)).mp ge
      apply (min_le_left _ _).trans
      unfold moment
      rw [← mul_assoc, ← mul_pow]
      exact le_mul_of_one_le_left (p.positive z) (one_le_pow₀ he)
  have i := maj.mono_nonneg (p.meas_cut n).aestronglyMeasurable
    (.of_forall (p.nn n)) bound
  refine ⟨i, (integral_mono_ae i maj bound).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ii (m.const_mul (R n ^ 2)), integral_const_mul, show (∫ z, I z ∂ν) =
      (μ.prod μ).real S * a n by rw [show I = S.indicator (fun _ => a n) from rfl,
        integral_indicator hs, setIntegral_const, smul_eq_mul]]
  have v := mul_le_mul_of_nonneg_left (sc.height n) (measureReal_nonneg (μ := ν) (s := S))
  rw [pow_add] at v
  have w := mul_le_mul_of_nonneg_right (show (μ.prod μ).real S * R n ^ d ≤ D from sc.volume n)
    (mul_nonneg sc.upper (sq_nonneg (R n)))
  linarith only [v, w]

/-- A Lipschitz error controls the form uniformly in the cutoff. -/
theorem Capped.linear_error (p : Capped J K a B c) (m : Integrable (moment ρ K) ν)
    (x : H) (n : ℕ) {L : ℝ}
    (hx : ∀ᵐ z ∂ν, ((J x) z.1 - (J x) z.2) ^ 2 ≤ L ^ 2 * ρ z ^ 2) :
    B n x x ≤ L ^ 2 * ∫ z, moment ρ K z ∂ν := by
  rw [p.diag, energy, ← integral_const_mul]
  apply integral_mono_ae (p.integrable _ _) (m.const_mul _)
  filter_upwards [hx] with z h
  unfold integrand moment
  rw [← mul_assoc]
  exact mul_le_mul h (min_le_left _ _) (p.nn _ _) (by positivity)

/-- A uniform cell error instead needs the total cutoff mass. -/
theorem Capped.constant_error (p : Capped J K a B c) (sc : Scale μ ρ a R d A D)
    (m : Integrable (moment ρ K) ν) (x : H) (n : ℕ) {L : ℝ}
    (hx : ∀ᵐ z ∂ν, ((J x) z.1 - (J x) z.2) ^ 2 ≤ L ^ 2) :
    B n x x ≤ (L * R n) ^ 2 * (D * A + ∫ z, moment ρ K z ∂ν) := by
  obtain ⟨int, est⟩ := p.mass sc m n
  rw [p.diag, energy]
  apply le_trans _ ((mul_le_mul_of_nonneg_left est (sq_nonneg L)).trans_eq (by ring))
  rw [← integral_const_mul]
  exact integral_mono_ae (p.integrable _ _) (int.const_mul _) (hx.mono fun z e =>
    mul_le_mul_of_nonneg_right e (p.nn _ _))

/-- Density in the original energy, compatible with its smooth-test closure. -/
def CoreTests (J : H →L[ℝ] Space μ) (K : X × X → ℝ) (T : Set H) : Prop :=
  ∀ u, Integrable (integrand K (J u)) ν → ∀ ε : ℝ, 0 < ε →
    ∃ v ∈ T, Integrable (integrand K (J (v - u))) ν ∧ energy K (J (v - u)) ≤ ε

theorem Capped.core_limit [CompleteSpace H] (p : Capped J K a B c)
    {T : Set H} (tests : CoreTests J K T)
    {u : H} (sol : Physical J K f u) {r : ℕ → ℕ} (path : Tendsto r atTop atTop)
    {W : ℕ → Submodule ℝ H} {y : ℕ → H} (disc : ∀ n, Trial B f (r n) (W n) (y n))
    (app : ∀ v ∈ T, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ w ∈ W n, B (r n) (w - v) (w - v) ≤ ε) :
    Tendsto y atTop (𝓝 u) := by
  apply p.rise.recover (p.identify.mpr sol) path disc
  intro ε he
  have pos : 0 < ε / 4 := by positivity
  obtain ⟨v, hv, hi, hb⟩ := tests u sol.1 _ pos
  filter_upwards [app v hv _ pos] with n hn
  obtain ⟨w, hw, hwv⟩ := hn
  refine ⟨w, hw, ?_⟩
  have b : B (r n) (v - u) (v - u) ≤ ε / 4 := by
    rw [p.diag]
    exact (integral_mono (p.integrable _ _) hi fun z =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans hb
  have h := p.rise.sum (r n) (w - v) (v - u)
  rw [sub_add_sub_cancel] at h
  linarith

end NonLocalLib.Application.S01
