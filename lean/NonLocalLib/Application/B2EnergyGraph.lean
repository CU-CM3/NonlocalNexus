module

public import NonLocalLib.Application.B2Symmetrization
public import NonLocalLib.Core.JumpBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B2 · The actual weighted graph for a variable horizon

Use the two-point coefficient in (3.8), with the unnormalized regional
volume. The second coordinate is the square-root weighted scalar jump.
No uniform bound on the row masses is assumed.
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

abbrev Field (Ω : Set E) := Lp ℝ 2 (reg Ω)

abbrev State (Ω : Set E) (q : E → ℝ → ℝ) :=
  graph (reg Ω) (coefficient (B2.kernel q) (fun _ => (1:ℝ)))

def J (Ω : Set E) (q : E → ℝ → ℝ) : State Ω q →L[ℝ] Field Ω where
  toFun z := z.val.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (WithLp.continuous_fst 2 _ _).comp continuous_subtypeVal

def G (Ω : Set E) (q : E → ℝ → ℝ) :
    State Ω q →L[ℝ] Lp ℝ 2 ((reg Ω).prod (reg Ω)) where
  toFun z := z.val.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (WithLp.continuous_snd 2 _ _).comp continuous_subtypeVal

theorem split_norm (u : State Ω q) :
    ‖u‖ ^ 2 = ‖J Ω q u‖ ^ 2 + ‖G Ω q u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

theorem Rows.pairing (h : Rows Ω r q δ) (u v : State Ω q) :
    Integrable (density q (J Ω q u) (J Ω q v)) ((reg Ω).prod (reg Ω)) ∧
      ⟪G Ω q u,G Ω q v⟫ = form Ω q (J Ω q u) (J Ω q v) := by
  let _ := h.finite
  have hu : ∀ᵐ p ∂(reg Ω).prod (reg Ω),
      G Ω q u p = jump (coefficient (B2.kernel q) (fun _ => (1:ℝ))) (J Ω q u) p := u.property
  have hv : ∀ᵐ p ∂(reg Ω).prod (reg Ω),
      G Ω q v p = jump (coefficient (B2.kernel q) (fun _ => (1:ℝ))) (J Ω q v) p := v.property
  have he : (fun p => ⟪G Ω q u p,G Ω q v p⟫) =ᵐ[(reg Ω).prod (reg Ω)]
      density q (J Ω q u) (J Ω q v) := by
    have hs : ∀ᵐ x ∂reg Ω, x ∈ Ω := ae_restrict_mem h.domain.measurableSet
    filter_upwards [hu,hv,endpoints hs] with p h₁ h₂ hp
    have hk : 0 ≤ B2.kernel q p.1 p.2 :=
      div_nonneg (add_nonneg ((h.radial _ hp.1).nonneg _ (norm_nonneg _))
        ((h.radial _ hp.2).nonneg _ (norm_nonneg _))) zero_le_two
    rw [h₁,h₂,density,Real.inner_apply,jump,jump,coefficient,
      real_inner_smul_right,real_inner_smul_right,Real.inner_apply,Real.inner_apply]
    conv_rhs => lhs; rw [← Real.sq_sqrt hk]
    ring
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) (G Ω q u) (G Ω q v)).congr he,?_⟩
  rw [L2.inner_def,integral_congr_ae he]
  rfl

def A (Ω : Set E) (q : E → ℝ → ℝ) : State Ω q →L[ℝ] State Ω q →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (G Ω q) (G Ω q)

theorem Rows.weak (h : Rows Ω r q δ) (u v : State Ω q) :
    A Ω q u v = form Ω q (J Ω q u) (J Ω q v) :=
  (h.pairing u v).2

#print axioms Rows.weak

end NonLocalLib.Application.B2
