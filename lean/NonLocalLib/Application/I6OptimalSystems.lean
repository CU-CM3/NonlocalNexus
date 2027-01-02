module

public import NonLocalLib.Application.I6PairTransfer
public import NonLocalLib.Application.I6RegionOptimal

/-! Physical optimal control with variable obstacles. -/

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

include hd hc hh hell in
-- claim: I6-t5-10@2
/-- Both optimality systems and the two bounds for variational discretization
with spatially varying obstacles. The control set is unchanged on the grid. -/
theorem variational_pair_bounds {lo hi : HOne Ξ.board} (hsym : D.Symmetric)
    (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    (hab : ∀ᵐ x ∂baseVol Ξ.board, values Ξ.board lo x ≤ values Ξ.board hi x)
    (hm : 0 < μ) (sign : s ≤ 1/2 → values Ξ.board lo ⊔ 0 ∈ Set.range B.inc ∧
      values Ξ.board hi ⊓ 0 ∈ Set.range B.inc)
    (hu : B.sob (1-s) u R₀) :
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial
    let K := boxOf (baseVol Ξ.board) (values Ξ.board lo) (values Ξ.board hi)
    System (D.StateEquation S) J K u μ ∧
    System (D.DiscreteEquation S V) J K u μ ∧
    ∀ v z vh w, Optimal (D.StateEquation S) J K u μ v z →
      Optimal (D.DiscreteEquation S V) J K u μ vh w →
    let r := rateFactor s γ (linearSize (costFactor A) C d N * κ) B.c Q *
      countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
    let c := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ c * r ∧ ‖J vh - J v‖ ≤ ((B.embed s)^2 * c + 1) * r := by
  intro J V K
  have hK : K.Nonempty := boxOf_nonempty hab
  have cK : IsClosed K := boxOf_closed _ _ _
  have vK : Convex ℝ K := boxOf_convex _ _ _
  let P := fun z w y y' : Lp ℝ 2 (baseVol Ξ.board) =>
      let r := rateFactor s γ (linearSize (costFactor A) C d N * κ) B.c Q *
        countRate Y (2*s) (1+s) (cellNumber ι M) d * (B.size (1-s) z + B.size (1-s) u)
      let c := controlFactor s (B.embed s) μ B
      ‖z-w‖ ≤ c * r ∧ ‖y' - y‖ ≤ ((B.embed s)^2 * c + 1) * r
  apply D.trace_transfer (S := S) ha hsym V K K u hm hK cK vK hK cK vK P
  intro z w hz hw h₁ h₂
  exact region_optimal hd ha hc hh hell R S diam height grade layers hq cover hab hm sign hu
    hz hw h₁ h₂

#print axioms variational_pair_bounds

end NonLocalLib.Application.I6.Graded.Fifth
