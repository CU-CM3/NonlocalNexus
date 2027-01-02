module

public import NonLocalLib.Application.I6RegionState
public import NonLocalLib.Application.I6PhysicalMinima
public import NonLocalLib.Application.I6ClosedCriterion

/-! What the elliptic estimate supplies, and both trace errors for the physical weak equations. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open NonLocalLib.Core.Extension NonLocalLib.Core.Energy
open Mesh Coordinates Cylinder
open NonLocalLib.Core.Optimality NonLocalLib.Core.Variational
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {Ξ : SimplexGrid d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol Ξ.board)) F}
variable [Fintype σ] {D : Form Ξ.board B A}
variable [CompleteSpace F] [Nonempty ι] {s Y γ κ Q : ℝ} {M : ℕ}
    (hd : Ξ.distinct) (ha : 1 ≤ A) (hc : (2*C)^d ≤ A) (hh : h ≤ A)
    (hell : Elliptic D) (R : Region D) (S : Scale s Y)
variable [NeZero d]
variable {μ R₀ a b : ℝ} {z w u : Lp ℝ 2 (baseVol Ξ.board)}

omit [Fintype σ] [Nonempty ι] [NeZero d] in
include ha hell in
-- claim: I6-t5-3@2
/-- With the estimate on the strong domain fixed, density of the test loads
is exactly the missing condition for strong solvability of all loads. -/
theorem strong_domain_test :
    D.completeTests ↔ ∀ x, B.inc.adjoint x ∈ D.strong := by
  rw [D.regular_iff ha]
  exact ⟨fun hD => ⟨⟨A, lt_of_lt_of_le zero_lt_one ha,
    fun x q hq => hell _ q hq x (fun w => B.inc.adjoint_inner_left w x)⟩, hD⟩, And.right⟩

include hd hc hh hell in
-- claim: I6-t5-3@2
/-- Existence, uniqueness and both trace estimates for the weak solutions,
including the trace space and a sufficient height for the original state. -/
theorem weak_state_bounds (hsym : D.Symmetric) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    {x : Lp ℝ 2 (baseVol Ξ.board)} (hx : B.sob (1-s) x R₀)
    (hu : fractional B.basis B.e s x u) :
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial
    V.map J.toLinearMap = Ξ.space ∧
    (∃! v, D.StateEquation S x v) ∧
    (∃! vh, D.DiscreteEquation S V x vh) ∧
    ∀ v vh, D.StateEquation S x v → D.DiscreteEquation S V x vh →
    let K := linearSize (costFactor A) C d N * κ
    let r := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) x
    ‖J v - J vh‖ ≤ rateFactor s γ K B.c Q * r ∧
    ((1+s)/((d:ℝ)+1) * Real.log (cellNumber ι M) ≤ B.c * Y / 2 →
      ‖u - J vh‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ K B.c Q) * r) := by
  have H := region_state hd ha hc hh hell R S diam height grade layers hq cover hx hu
  intro J V
  refine ⟨H.1, ⟨J.adjoint x, (D.state_iff ha hsym x _).2 rfl,
    fun v hv => (D.state_iff ha hsym x v).1 hv⟩, ⟨extension J V x,
    (D.discrete_iff ha hsym V x _).2 rfl, fun v hv => (D.discrete_iff ha hsym V x v).1 hv⟩, ?_⟩
  intro v vh hv hh'
  rw [(D.state_iff ha hsym x v).1 hv, (D.discrete_iff ha hsym V x vh).1 hh']
  exact H.2

#print axioms strong_domain_test
#print axioms weak_state_bounds

end NonLocalLib.Application.I6.Graded.Fifth
