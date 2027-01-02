module

public import NonLocalLib.Application.B2RadialRow
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# B2 · Normalization and integrability up to the interface

The distance bound keeps each active row inside the domain. The physical variable in both the normalization and the test integral is the second endpoint.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Directional Isotropic Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E → ℝ} {M N : ℝ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ}

open scoped Gradient

variable {Ω : Set E} {r : E → ℝ} {q : E → ℝ → ℝ} {δ : ℝ}

/-- Here q(x,·) is twice the normalized one-endpoint contribution in
(3.8). This convention records (3.9) as a full moment of dimension n. -/
structure Rows (Ω : Set E) (r : E → ℝ) (q : E → ℝ → ℝ) (δ : ℝ) : Prop where
  domain : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  small : δ ≤ 1
  kernel : Measurable (Function.uncurry q)
  radius : ∀ x ∈ Ω, 0 < r x ∧ r x ≤ δ ∧ r x ≤ infDist x Ωᶜ
  radial : ∀ x ∈ Ω, Profile E (q x)
  ends : ∀ x ∈ Ω, ∀ s, r x ≤ s → q x s = 0

def single (q : E → ℝ → ℝ) (u v : E → ℝ) (x y : E) :=
  q x ‖y-x‖ * ((u y - u x) * (v y - v x))

def kernel (q : E → ℝ → ℝ) (x y : E) := (q x ‖y-x‖ + q y ‖y-x‖) / 2

def density (q : E → ℝ → ℝ) (u v : E → ℝ) (p : E × E) :=
  kernel q p.1 p.2 * ((u p.2 - u p.1) * (v p.2 - v p.1))

def form (Ω : Set E) (q : E → ℝ → ℝ) (u v : E → ℝ) :=
  ∫ p, density q u v p ∂(volume.restrict Ω).prod (volume.restrict Ω)

theorem Rows.outside (h : Rows Ω r q δ) {x : E} (hx : x ∈ Ω) (y : E) (hy : y ∉ Ω) :
    q x ‖y-x‖ = 0 := by
  apply h.ends x hx
  rw [← dist_eq_norm,dist_comm]
  exact (h.radius x hx).2.2.trans (infDist_le_dist_of_mem (show y ∈ Ωᶜ from hy))

theorem Rows.normalized (h : Rows Ω r q δ) {x : E} (hx : x ∈ Ω) :
    (∫ y in Ω, q x ‖y-x‖ / 2 * ‖y-x‖ ^ 2) = (finrank ℝ E:ℝ) / 2 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [h.outside hx y hy])]
  have he (y : E) : q x ‖y-x‖ / 2 * ‖y-x‖ ^ 2 = q x ‖y-x‖ * ‖y-x‖ ^ 2 / 2 := by ring
  simp_rw [he]
  rw [integral_div,integral_sub_right_eq_self (fun z : E => q x ‖z‖ * ‖z‖ ^ 2) x,
    (h.radial x hx).normalized]

theorem Rows.single_eq (h : Rows Ω r q δ) {x : E} (hx : x ∈ Ω) (u v : E → ℝ) :
    (∫ y in Ω, single q u v x y) = ∫ z, bondRow (q x) u v x z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [single,h.outside hx y hy]),
    ← integral_add_left_eq_self (single q u v x) x]
  simp only [single,bondRow,inc,add_sub_cancel_left]

theorem Rows.single_int (h : Rows Ω r q δ) {x : E} (hx : x ∈ Ω)
    (b : SmoothBound u M) (c : SmoothBound v N) :
    Integrable (single q u v x) ∧
    (∫ y in Ω, ‖single q u v x y‖) ≤ 4 * M * N * finrank ℝ E := by
  have p := h.radial x hx
  have he (y : E) : single q u v x y = bondRow (q x) u v x (y-x) := by
    simp [bondRow,inc,single]
  have hi : Integrable (single q u v x) := by
    rw [show single q u v x = _ from funext he]
    exact (row_finite p b c x).comp_sub_right x
  refine ⟨hi,(setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _)).trans ?_⟩
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun z => ‖bondRow (q x) u v x z‖) x]
  exact (integral_mono (row_finite p b c x).norm (p.finite.const_mul _)
    (row_domination p b c x)).trans_eq (by rw [integral_const_mul,p.normalized])

#print axioms Rows.normalized
#print axioms Rows.single_int

end NonLocalLib.Application.B2
