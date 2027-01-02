module

public import NonLocalLib.Application.B2EnergyGraph
public import NonLocalLib.Application.B2Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · Constrained domains and the constant mode

The Dirichlet space is the graph closure of compactly supported tests.
For Neumann data the scalar constraint is the integral of the first
coordinate. The constant field is in the graph even for a singular
kernel. These are different subspaces of the space on p. 1056.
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

def compactStates (Ω : Set E) (q : E → ℝ → ℝ) : Set (State Ω q) :=
  {z | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
    ⇑(J Ω q z) =ᵐ[reg Ω] f}

def variationD (Ω : Set E) (q : E → ℝ → ℝ) :=
  (Submodule.span ℝ (compactStates Ω q)).topologicalClosure

def Gap (V : Submodule ℝ (State Ω q)) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ V, ‖J Ω q u‖ ^ 2 ≤ C * ‖G Ω q u‖ ^ 2

theorem Gap.coercivity {V : Submodule ℝ (State Ω q)} (h : Gap V) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ V, c * ‖u‖ ^ 2 ≤ A Ω q u u := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(C+1)⁻¹,by positivity,?_⟩
  intro u hu
  change _ ≤ ⟪G Ω q u,G Ω q u⟫
  rw [inv_mul_le_iff₀ (by positivity : 0 < C+1),split_norm,real_inner_self_eq_norm_sq]
  linarith only [h u hu]

variable [IsFiniteMeasure (reg Ω)]

def unitState (Ω : Set E) [IsFiniteMeasure (reg Ω)] (q : E → ℝ → ℝ) : State Ω q := by
  let f : Field Ω := Lp.const 2 (reg Ω) (1:ℝ)
  refine ⟨WithLp.toLp 2 (f,0),?_⟩
  change ∀ᵐ p ∂(reg Ω).prod (reg Ω), (0 : Lp ℝ 2 ((reg Ω).prod (reg Ω))) p =
    jump (coefficient (B2.kernel q) (fun _ => (1:ℝ))) f p
  filter_upwards [Lp.coeFn_zero ℝ 2 ((reg Ω).prod (reg Ω)),
    endpoints (Lp.coeFn_const 2 (reg Ω) (1:ℝ))] with p hp he
  unfold jump
  rw [hp,show f p.1 = 1 from he.1,show f p.2 = 1 from he.2,sub_self,inner_zero_left]
  rfl

def mass (Ω : Set E) [IsFiniteMeasure (reg Ω)] (q : E → ℝ → ℝ) :
    StrongDual ℝ (State Ω q) :=
  (innerSL ℝ (Lp.const 2 (reg Ω) (1:ℝ))).comp (J Ω q)

theorem mass_eq (u : State Ω q) : mass Ω q u = ∫ x in Ω, J Ω q u x := by
  change ⟪Lp.const 2 (reg Ω) (1:ℝ),J Ω q u⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (reg Ω) (1:ℝ)] with x hx
  rw [hx,Function.const_apply,Real.inner_apply,one_mul]

theorem mass_unit (q : E → ℝ → ℝ) : mass Ω q (unitState Ω q) = volume.real Ω := by
  rw [mass_eq]
  have he : (fun x => J Ω q (unitState Ω q) x) =ᵐ[reg Ω] (fun _ => (1:ℝ)) :=
    Lp.coeFn_const 2 (reg Ω) _
  exact (integral_congr_ae he).trans (by rw [reg,setIntegral_const,smul_eq_mul,mul_one])

theorem no_unit_force (u : State Ω q) :
    A Ω q u (unitState Ω q) = 0 ∧ A Ω q (unitState Ω q) u = 0 := by
  have he : G Ω q (unitState Ω q) = 0 := rfl
  change ⟪G Ω q u,G Ω q (unitState Ω q)⟫ = 0 ∧ ⟪G Ω q (unitState Ω q),G Ω q u⟫ = 0
  rw [he,inner_zero_right,inner_zero_left]
  trivial

#print axioms Gap.coercivity
#print axioms mass_unit
#print axioms no_unit_force

end NonLocalLib.Application.B2
