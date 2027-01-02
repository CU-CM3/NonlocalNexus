module

public import NonLocalLib.Application.B2BoundarySpaces
import Mathlib.Tactic.Linarith

/-!
# B2 · Variational consequences of the nonlocal Poincaré bound

Tao, Tian and Du, pp. 1056–1060. Separate the geometric gap from its consequences. The loads are continuous functionals on the graph. In a shifted problem the energy-dual norm is that of the corrected load.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B2

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open JumpSpace
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {r : E → ℝ} {q : E → ℝ → ℝ} {δ : ℝ}

open B2Variational

/-- Norm of the shifted functional computed against the bond seminorm. -/
def admissibleBounds (V : Submodule ℝ (State Ω q)) (g : State Ω q)
    (F : StrongDual ℝ (State Ω q)) :=
  {t : ℝ | 0 ≤ t ∧ ∀ v ∈ V,
    |F v - form Ω q (J Ω q g) (J Ω q v)| ≤ t * ‖G Ω q v‖}

theorem Rows.dual_exact (h : Rows Ω r q δ) (V : Submodule ℝ (State Ω q))
    (F : StrongDual ℝ (State Ω q)) (g u : State Ω q) (hu : u - g ∈ V)
    (hw : ∀ v ∈ V, form Ω q (J Ω q u) (J Ω q v) = F v) :
    IsLeast (admissibleBounds V g F) ‖G Ω q (u-g)‖ := by
  have he (v : State Ω q) (hv : v ∈ V) :
      F v - form Ω q (J Ω q g) (J Ω q v) = ⟪G Ω q (u-g),G Ω q v⟫ := by
    rw [map_sub,inner_sub_left,(h.pairing _ _).2,(h.pairing _ _).2,hw v hv]
  refine ⟨⟨norm_nonneg _, fun v hv => ?_⟩,?_⟩
  · rw [he _ hv]
    exact abs_real_inner_le_norm _ _
  intro t ht
  have hb := ht.2 _ hu
  rw [he _ hu,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at hb
  rcases (norm_nonneg (G Ω q (u-g))).eq_or_lt with hz | hp
  · rw [← hz]
    exact ht.1
  exact le_of_mul_le_mul_right hb hp

-- claim: B2-result-1@2
/-- Lemma 3.2 and the shifted variational problems with (3.12) supplied.
The integral form determines a unique point in the affine class. The
energy seminorm of its correction is the exact dual bound. This does
not prove the geometric Poincaré inequality for either constrained space. -/
theorem affine_problem (h : Rows Ω r q δ) (V : Submodule ℝ (State Ω q))
    (hcl : IsClosed (V : Set (State Ω q))) (gap : Gap V) (g : State Ω q)
    (F : StrongDual ℝ (State Ω q)) :
    (∃! u, u - g ∈ V ∧ ∀ v ∈ V, form Ω q (J Ω q u) (J Ω q v) = F v) ∧
    ∀ u, u - g ∈ V → (∀ v ∈ V, form Ω q (J Ω q u) (J Ω q v) = F v) →
      IsLeast (admissibleBounds V g F) ‖G Ω q (u-g)‖ := by
  let _ : CompleteSpace V := hcl.completeSpace_coe
  obtain ⟨c,hc,hb⟩ := gap.coercivity
  refine ⟨?_, fun u hu hw => h.dual_exact V F g u hu hw⟩
  simpa only [h.weak] using (lifted (A Ω q) V F g hc hb).1

-- claim: B2-result-1@2
/-- Graph-closure Dirichlet space, with a given lift of the boundary
data. The zero lift gives the homogeneous case. -/
theorem dirichlet_lift (h : Rows Ω r q δ) (gap : Gap (variationD Ω q)) (g : State Ω q)
    (F : StrongDual ℝ (State Ω q)) :
    ∃! u, u - g ∈ variationD Ω q ∧
      ∀ v ∈ variationD Ω q, form Ω q (J Ω q u) (J Ω q v) = F v :=
  (affine_problem h _ (Submodule.isClosed_topologicalClosure _) gap g F).1

variable [IsFiniteMeasure (reg Ω)]

-- claim: B2-result-1@2
/-- Modified Neumann equation (3.19) given the mean-zero gap. The load
F includes the auxiliary Laplacian. The remaining correction is the
bilinear form of the prescribed auxiliary function. -/
theorem neumann_shift (h : Rows Ω r q δ) (gap : Gap (mass Ω q).ker)
    (a : State Ω q) (F : StrongDual ℝ (State Ω q)) :
    ∃! u, (∫ x in Ω, J Ω q (u-a) x) = 0 ∧ ∀ v, (∫ x in Ω, J Ω q v x) = 0 →
      form Ω q (J Ω q u) (J Ω q v) = F v + form Ω q (J Ω q a) (J Ω q v) := by
  have he := (affine_problem h _ (mass Ω q).isClosed_ker gap a (F + A Ω q a)).1
  change ∃! u, mass Ω q (u-a) = 0 ∧ ∀ v, mass Ω q v = 0 →
    form Ω q (J Ω q u) (J Ω q v) = F v + A Ω q a v at he
  simpa only [mass_eq,h.weak] using he

-- claim: B2-result-1@2
/-- Test all graph fields in the pure Neumann problem. Compatibility
is necessary and sufficient and all solutions differ by constants,
provided the mean-zero space satisfies (3.12). -/
theorem compatible (h : Rows Ω r q δ) (hp : 0 < volume.real Ω)
    (gap : Gap (mass Ω q).ker) (F : StrongDual ℝ (State Ω q)) :
    (∃! u, (∫ x in Ω, J Ω q u x) = 0 ∧ (∀ v, form Ω q (J Ω q u) (J Ω q v) = F v) ∧
      ∀ w, (∀ v, form Ω q (J Ω q w) (J Ω q v) = F v) ↔
        ∃ t : ℝ, w = u + t • unitState Ω q) ↔ F (unitState Ω q) = 0 := by
  let m := (volume.real Ω)⁻¹ • mass Ω q
  have hu : m (unitState Ω q) = 1 := by
    change (volume.real Ω)⁻¹ * mass Ω q (unitState Ω q) = 1
    rw [mass_unit,
      inv_mul_cancel₀ hp.ne']
  have hz (u : State Ω q) : m u = 0 ↔ mass Ω q u = 0 := by
    change (volume.real Ω)⁻¹ * mass Ω q u = 0 ↔ _
    simp [hp.ne']
  obtain ⟨c,hc,hb⟩ := gap.coercivity
  have res := neumann (A Ω q) m F (unitState Ω q) hu no_unit_force hc
    (fun u hf => hb u ((hz u).mp hf))
  simpa only [hz,mass_eq,h.weak] using res

#print axioms affine_problem
#print axioms dirichlet_lift
#print axioms neumann_shift
#print axioms compatible

end NonLocalLib.Application.B2
