module

public import NonLocalLib.Application.I6PhysicalMinima

/-! Transport any reduced estimate to both physical optimality systems. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Form
open MeasureTheory Filter Set Topology
open NonLocalLib.Core.Energy NonLocalLib.Core.Extension
open H7Continue Reference Cylinder
open NonLocalLib.Core.Optimality NonLocalLib.Core.Variational Mesh
variable {d N : ℕ} {h C A s Y : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable (D : Form T B A) [CompleteSpace F] {S : Scale s Y}
local notation "H₀" => Lp ℝ 2 (baseVol T)

-- claim: I6-t5-10@2
/-- This transfer allows distinct continuous and discrete control sets. -/
theorem trace_transfer (ha : 1 ≤ A) (hsym : D.Symmetric)
    (V : Submodule ℝ (Cylinder.energy B S)) [V.HasOrthogonalProjection]
    (K L : Set H₀) (u : H₀) {μ : ℝ} (hm : 0 < μ)
    (hK : K.Nonempty) (cK : IsClosed K) (vK : Convex ℝ K)
    (hL : L.Nonempty) (cL : IsClosed L) (vL : Convex ℝ L)
    (P : H₀ → H₀ → H₀ → H₀ → Prop) :
    let J := (cylinder B S (D.injective ha)).J
    (∀ z w, z ∈ K → w ∈ L →
      IsMinOn (NonLocalLib.Core.Optimality.cost (state J) u μ) K z →
      IsMinOn (NonLocalLib.Core.Optimality.cost (discrete J V) u μ) L w →
      P z w (state J z) (discrete J V w)) →
    System (D.StateEquation S) J K u μ ∧
    System (D.DiscreteEquation S V) J L u μ ∧
    ∀ v z vh w, Optimal (D.StateEquation S) J K u μ v z →
      Optimal (D.DiscreteEquation S V) J L u μ vh w → P z w (J v) (J vh) := by
  intro J est
  have H := D.both_systems (S := S) (target := u) ha hsym V L hK cK vK hL cL vL hm
  refine ⟨H.1, H.2, ?_⟩
  intro v z vh w hv hw
  have h₁ := (D.continuous_minimum (S := S) (v := v) (r := z)
    (K₀ := K) (target := u) (μ := μ) ha hsym).mp hv
  have h₂ := (D.grid_minimum (S := S) (v := vh) (r := w)
    (K₀ := L) (target := u) (μ := μ) ha hsym V).mp hw
  rw [h₁.2.1, h₂.2.1]
  exact est z w h₁.1 h₂.1 h₁.2.2 h₂.2.2

#print axioms trace_transfer

end NonLocalLib.Application.I6.Graded.Fifth.Form
