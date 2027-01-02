module

public import NonLocalLib.Application.I5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · affine states and the coupled optimality system

The first component of a graph vector is the nonlocal gradient and the second
its restriction to the observation region. The lift may have nonzero energy.
Use twice the cost in (3.1) and the control equation without dividing by β.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Optimality Variational

/-- The state equation with a prescribed volume lift. -/
def Admissible (V : Submodule ℝ (F × H)) (g u : F × H) (f : H) : Prop :=
  u - g ∈ V ∧ ∀ v ∈ V, ⟪u.1, v.1⟫ = ⟪f, v.2⟫

/-- The three weak equations (3.9)–(3.10) on the homogeneous graph. -/
def System (V : Submodule ℝ (F × H)) (g : F × H) (t : H) (β : ℝ)
    (u w : F × H) (f : H) : Prop :=
  Admissible V g u f ∧ w ∈ V ∧ β • f + w.2 = 0 ∧
    ∀ v ∈ V, ⟪w.1, v.1⟫ = ⟪u.2 - t, v.2⟫

/-- Map a homogeneous function to its energy and observation coordinates. -/
def graph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E →L[ℝ] F) (J : E →L[ℝ] H) : Submodule ℝ (F × H) :=
  LinearMap.range (G.toLinearMap.prod J.toLinearMap)

theorem normal_equation (S : H →L[ℝ] H) (sym : S.IsSymmetric)
    {y f : H} {β : ℝ} (st : Stationary S y β univ f) :
    β • f + S (S f - y) = 0 := by
  let r := β • f + S (S f - y)
  have h := st (f - r) (mem_univ _)
  have hs (x z : H) : ⟪S x, z⟫ = ⟪x, S z⟫ := sym x z
  rw [sub_right_comm, sub_self, zero_sub, map_neg, inner_neg_right, inner_neg_right,
    ← hs] at h
  have e : ⟪r, r⟫ = β * ⟪f, r⟫ + ⟪S (S f - y), r⟫ := by
    change ⟪β • f + S (S f - y), r⟫ = _
    rw [inner_add_left, real_inner_smul_left]
  rw [real_inner_self_eq_norm_sq] at e
  change r = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg r])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- claim: I5-result-1@2
/-- Theorem 3.1 with the affine lift retained. The minimizing state and
control are unique, and some adjoint realizes all three weak equations. -/
theorem optimal_pair [CompleteSpace H] (G : E →L[ℝ] F) (J : E →L[ℝ] H)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hc : IsCoercive B)
    (energy : ∀ p v, B p v = ⟪G p, G v⟫)
    (g : F × H) (t : H) {β : ℝ} (hβ : 0 < β) :
    ∃ p : (F × H) × H,
      Admissible (graph G J) g p.1 p.2 ∧
      (∀ u f, Admissible (graph G J) g u f →
        ‖p.1.2 - t‖ ^ 2 + β * ‖p.2‖ ^ 2 ≤ ‖u.2 - t‖ ^ 2 + β * ‖f‖ ^ 2) ∧
      (∃ w, System (graph G J) g t β p.1 w p.2) ∧
      ∀ q : (F × H) × H, Admissible (graph G J) g q.1 q.2 →
        (∀ u f, Admissible (graph G J) g u f →
          ‖q.1.2 - t‖ ^ 2 + β * ‖q.2‖ ^ 2 ≤ ‖u.2 - t‖ ^ 2 + β * ‖f‖ ^ 2) →
        q = p := by
  let L := pivotLoad G g.1
  let A (f : H) := solve B hc (pivotLoad J f - L)
  let U (f : H) := g + (G (A f), J (A f))
  let S := pivotSolution J B hc
  let y := t - (g.2 - J (solve B hc L))
  have red (f : H) : (U f).2 - t = S f - y := by
    change g.2 + J (solve B hc (pivotLoad J f - L)) - t =
      J (solve B hc (pivotLoad J f)) - (t - (g.2 - J (solve B hc L)))
    rw [map_sub, map_sub]
    abel
  have feasible (f : H) : Admissible (graph G J) g (U f) f := by
    refine ⟨⟨A f, by simp [U]⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    change ⟪g.1 + G (A f), G v⟫ = ⟪f, J v⟫
    rw [inner_add_left, ← energy, show B (A f) v = ⟪f, J v⟫ - ⟪g.1, G v⟫ from
      solve_apply B hc (pivotLoad J f - L) v]
    exact add_sub_cancel _ _
  have unique (u : F × H) (f : H) (h : Admissible (graph G J) g u f) : u = U f := by
    obtain ⟨v, hv⟩ := h.1
    change (G v, J v) = u - g at hv
    have he : v = A f := by
      apply eq_solve B hc
      intro z
      have hz := h.2 (G z, J z) ⟨z, rfl⟩
      change ⟪u.1, G z⟫ = ⟪f, J z⟫ at hz
      change B v z = ⟪f, J z⟫ - ⟪g.1, G z⟫
      rw [energy, show G v = u.1 - g.1 from congrArg Prod.fst hv, inner_sub_left, hz]
    rw [he] at hv
    exact (eq_add_of_sub_eq' hv.symm)
  obtain ⟨f, ⟨hf, hmin⟩, hu⟩ := existsUnique_minimum S y β univ_nonempty isClosed_univ
    convex_univ hβ
  refine ⟨(U f, f), feasible _, ?_, ?_, ?_⟩
  · intro u z hz
    change ‖(U f).2 - t‖ ^ 2 + β * ‖f‖ ^ 2 ≤ _
    rw [unique u z hz, red, red]
    exact hmin (mem_univ z)
  · let a := solve B hc (pivotLoad J ((U f).2 - t))
    refine ⟨(G a, J a), feasible f, ⟨a, rfl⟩, ?_, ?_⟩
    · have sym : S.IsSymmetric := symmetric J B hc (by
        intro v z
        rw [energy, energy, real_inner_comm])
      change β • f + S ((U f).2 - t) = 0
      rw [red]
      exact normal_equation S sym ((minimum_iff S y β isClosed_univ
        convex_univ hβ hf).mp hmin)
    · rintro _ ⟨z, rfl⟩
      change ⟪G a, G z⟫ = ⟪(U f).2 - t, J z⟫
      rw [← energy]
      exact pivotSolution_apply J B hc _ z
  · rintro ⟨u, z⟩ hz hzmin
    change Admissible (graph G J) g u z at hz
    have e := unique u z hz
    have he : z = f := by
      apply hu
      refine ⟨mem_univ z, ?_⟩
      intro w _
      have h := hzmin _ _ (feasible w)
      change ‖u.2 - t‖ ^ 2 + β * ‖z‖ ^ 2 ≤ _ at h
      rw [e, red, red] at h
      exact h
    rw [e, he]

#print axioms optimal_pair

end NonLocalLib.Application.I5
