module

public import NonLocalLib.Application.C7UniformInverse
public import NonLocalLib.Application.C7ConeSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · two Dirichlet solution operators in the 2018 preprint

In the nonsymmetric class use the uniform lower row condition. For an
even double-cone law construct the inverse directly, so the localized
Sobolev estimate applies to the difference of its outputs at any two loads.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open C7Graph C7Comparison C7Truncation C7Shift C7Tripods
open C9 C9.Dirichlet E6Continue.Spectral Interior
open scoped ContDiff

variable {n : ℕ} [NeZero n]
local notation "X" => C9.Space n

-- claim: C7-result-1@2
/-- Revised Theorem 2.5 and Theorem 3.1 of arXiv:1805.08817v1. The first
inverse is stable in the full projected graph norm. The cone inverse is
defined on L², solves the exterior problem at each supported load, and
gains 2s derivatives after multiplication by a smooth interior cutoff. -/
theorem dirichlet_stability (Ω : Set X) (hΩ : Bornology.IsBounded Ω) :
    (∀ (k a t : X × X → ℝ) (C D P : ℝ),
      (∀ z, 0 ≤ k z) → Comparison (system Ω k a t) C D →
      Cancellation (system Ω k a t) → 0 ≤ P →
      (∀ u : (system Ω k a t).space, ‖(system Ω k a t).state u‖ ^ 2 ≤
        P * ‖(system Ω k a t).field u‖ ^ 2) →
      ∃ A : StrongDual ℝ (system Ω k a t).space →L[ℝ] (system Ω k a t).space,
        (∀ f, ‖A f‖ ≤ 2 * (P + 1) * ‖f‖) ∧
        (∀ f u, (∀ v, C7Shift.weak (system Ω k a t) u v = f v) ↔ u = A f) ∧
        ∀ f g, ‖A f - A g‖ ≤ 2 * (P + 1) * ‖f - g‖) ∧
    (∀ (Λ : Set X) (s r a b : ℝ), 0 < s → s < 1 → 0 ≤ r →
      Cone Λ → (∀ z, -z ∈ Λ ↔ z ∈ Λ) →
      ∀ m : X → ℝ, Measurable m → (∀ z, m (-z) = m z) → 0 < a → 0 < b →
      (∀ z, a ≤ m z ∧ m z ≤ b) →
      ∃ S : VectorField n →L[ℝ] VectorField n,
        (∀ f, Supported Ω f → ∀ u, Interior.Dirichlet Ω (coneKernel s r Λ m) f u ↔ u = S f) ∧
        ∀ η : X → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
          ∃ K : ℝ, 0 < K ∧ ∀ f g, Supported Ω f → Supported Ω g →
            ∃ v : VectorField n, (∀ᵐ x : X, v x = η x • (S f x - S g x)) ∧
              InSobolev (2*s) v ∧ Integrable (energyDensity (2*s) v) ∧
              seminorm (2*s) v ≤ K * ‖f - g‖) := by
  constructor
  · intro k a t C D P hk h hc hp pk
    exact controlled_inverse Ω k a t hk h hc hp pk
  · intro Λ s r a b hs hl hr hΛ he m hm hev ha hb H
    have law := cone_law hs hl hr hΛ he m hm hev ha hb H
    obtain ⟨S, solves⟩ := solve_cone law hΩ
    refine ⟨S, solves, ?_⟩
    intro η hd hk hη
    obtain ⟨K, pos, bound⟩ := interior_regular hΩ hs hl hr hΛ he m hm hev ha hb H η hd hk hη
    refine ⟨K, pos, ?_⟩
    intro f g hf hg
    have sub : Supported Ω (f - g) := by
      filter_upwards [hf, hg, Lp.coeFn_sub f g] with x fx gx eq
      intro hx
      simp only [eq, Pi.sub_apply, fx hx, gx hx, sub_zero]
    have d := (solves (f - g) sub _).mpr (map_sub S f g).symm
    obtain ⟨v, ev, reg, fin, est⟩ := bound _ _ d
    refine ⟨v, ?_, reg, fin, est⟩
    filter_upwards [ev, Lp.coeFn_sub (S f) (S g)] with x e q
    exact e.trans (congrArg (η x • ·) q)

#print axioms dirichlet_stability

end NonLocalLib.Application.C7
