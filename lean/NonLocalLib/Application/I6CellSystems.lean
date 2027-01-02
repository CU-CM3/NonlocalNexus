module

public import NonLocalLib.Application.I6PairTransfer
public import NonLocalLib.Application.I6RegionCells

/-! Optimal pairs with cell controls and their exact feasible set. -/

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
-- claim: I6-t5-16@2
/-- The physical continuous and grid optimality systems with different
control sets, including admissibility of the cell coefficients and the
control and fractional trace estimates for their unique solutions. -/
theorem cell_pair_bounds (hsym : D.Symmetric)
    (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) {o : Plane d} (cover : body Ξ.board ⊆ closedBall o (Q*κ/C))
    (hab : a ≤ b) (hm : 0 < μ) (sign : s ≤ 1/2 → a ≤ 0 ∧ 0 ≤ b)
    (hu : B.sob (1-s) u R₀) :
    let J := (cylinder B S (D.injective ha)).J
    let V := gridSpace B S (D.injective ha) γ M (R.hats ha Ξ.shapes).trial
    let K := box (baseVol Ξ.board) a b
    let L := discreteBox Ξ.board a b
    System (D.StateEquation S) J K u μ ∧
    System (D.DiscreteEquation S V) J L u μ ∧
    (∀ w, w ∈ L ↔ MemLp (w : Plane d → ℝ) ∞ (baseVol Ξ.board) ∧
      ∃ r, (∀ i, r i ∈ Icc a b) ∧ step Ξ.board r = w) ∧
    ∀ v z vh w, Optimal (D.StateEquation S) J K u μ v z →
      Optimal (D.DiscreteEquation S V) J L u μ vh w →
    ∃ p : HOne Ξ.board, values Ξ.board p = z ∧ (s ≤ 1/2 → (R.ordinary ha).trace p = 0) ∧
    let k := (R.ordinary ha).param B s
    let A₀ := totalFactor s γ (linearSize (costFactor A) C d N * κ) (meanSize (costFactor A) d * κ) μ B * (Q*k) *
      (countRate Y (2*s) 1 (cellNumber ι M) d * (‖p‖ + B.size (1-s) u))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧ B.sob s (J vh - J v) ((B.embed s * D₀+1)*A₀) := by
  intro J V K L
  have P := Ξ.physical hd ha hc
  have hK : K.Nonempty := box_nonempty hab
  have cK : IsClosed K := box_closed _ _ _
  have vK : Convex ℝ K := box_convex _ _ _
  have hL : L.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hK
    exact ⟨_, (P.admissible_means u₀ hu₀).2⟩
  have cL : IsClosed L := cK.inter P.closed
  have vL : Convex ℝ L := vK.inter (controls Ξ.board).convex
  let test := fun z w y y' : Lp ℝ 2 (baseVol Ξ.board) =>
      ∃ p : HOne Ξ.board, values Ξ.board p = z ∧ (s ≤ 1/2 → (R.ordinary ha).trace p = 0) ∧
      let k := (R.ordinary ha).param B s
      let A₀ := totalFactor s γ (linearSize (costFactor A) C d N * κ) (meanSize (costFactor A) d * κ) μ B * (Q*k) *
        (countRate Y (2*s) 1 (cellNumber ι M) d * (‖p‖ + B.size (1-s) u))
      let D₀ := cellFactor₀ μ (B.embed s)
      ‖w-z‖ ≤ D₀ * A₀ ∧ B.sob s (y' - y) ((B.embed s * D₀+1)*A₀)
  have H := D.trace_transfer (S := S) ha hsym V K L u hm hK cK vK hL cL vL test
    (fun z w hz hw h₁ h₂ => region_cells hd ha hc hh hell R S diam height grade layers
      hq cover hab hm sign hu hz hw h₁ h₂)
  exact ⟨H.1, H.2.1, P.exact_box, H.2.2⟩

#print axioms cell_pair_bounds

end NonLocalLib.Application.I6.Graded.Fifth
