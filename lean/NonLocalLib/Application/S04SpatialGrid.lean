module

public import NonLocalLib.Application.S04
public import NonLocalLib.Core.LinearEvolution
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · bounded finite-band generators on the full line

The coefficients may be the hat quadrature weights of (21). The evolution
variable remains continuous. Absolute summability gives spatial decay and
justifies evaluation of the bilateral series on the unit circle.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S04

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open LinearEvolution CircleQuadrature
open scoped lp
variable {M N : ℕ} {a : ℕ → ℝ} {T : ℝ}

abbrev Grid := ℓ¹(ℤ, ℂ)
abbrev Operator := Grid →L[ℝ] Grid

theorem grid_sum (u : Grid) : Summable (fun i => ‖u i‖) := by
  simpa using u.memℓp.summable

theorem norm_grid (u : Grid) : ‖u‖ = ∑' i, ‖u i‖ := by
  simpa using lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) u

theorem vanishes (u : Grid) : Tendsto (fun i => ‖u i‖) cofinite (𝓝 0) :=
  (grid_sum u).tendsto_cofinite_zero

def weighted (σ : ℤ ≃ ℤ) (w : ℤ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) : Operator := by
  have dom (u : Grid) (i : ℤ) : ‖w i * u (σ i)‖ ≤ ‖u (σ i)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i)
  have sum (u : Grid) : Summable (fun i => ‖u (σ i)‖) :=
    (grid_sum u).comp_injective σ.injective
  have pick (u : Grid) : Summable (fun i => ‖w i * u (σ i)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (dom u) (sum u)
  let W : Grid →ₗ[ℝ] Grid :=
    { toFun := fun u => ⟨fun i => w i * u (σ i),
        (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mpr (by simpa using pick u)⟩
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        exact mul_add _ _ _
      map_smul' := by
        intro r u
        apply lp.ext
        funext i
        change w i * (r • u (σ i)) = r • (w i * u (σ i))
        rw [mul_smul_comm] }
  refine W.mkContinuous 1 ?_
  intro u
  rw [one_mul, norm_grid, norm_grid]
  exact ((pick u).tsum_le_tsum (dom u) (sum u)).trans_eq (σ.tsum_eq fun i => ‖u i‖)

def crop (P : ℤ → Prop) : Operator :=
  weighted (Equiv.refl _) (fun i => if P i then 1 else 0) (by intro i; split <;> simp)

@[simp] theorem crop_at (P : ℤ → Prop) (u : Grid) (i : ℤ) :
    crop P u i = if P i then u i else 0 := by
  change (if P i then 1 else (0 : ℂ)) * u i = _
  split <;> simp

def move (k : ℤ) : Operator :=
  weighted (Equiv.addRight k) (fun _ => 1) (by simp)

@[simp] theorem move_at (k : ℤ) (u : Grid) (i : ℤ) :
    move k u i = u (i + k) := one_mul _

/-- Equation (22) on the entire integer grid. -/
def stencil (M : ℕ) (a : ℕ → ℝ) : Operator :=
  ∑ m ∈ Finset.Icc 1 M, a m • (move (-(m : ℤ)) - 2 • ContinuousLinearMap.id ℝ Grid +
    move (m : ℤ))

theorem stencil_at (M : ℕ) (a : ℕ → ℝ) (u : Grid) (i : ℤ) :
    stencil M a u i = ∑ m ∈ Finset.Icc 1 M, a m •
      (u (i - (m : ℤ)) - 2 * u i + u (i + (m : ℤ))) := by
  simp [stencil, sub_eq_add_neg, two_smul, two_mul]

theorem nearby {u v : Grid} {i : ℤ} (h : ∀ j : ℤ, i - M ≤ j → j ≤ i + M → u j = v j) :
    stencil M a u i = stencil M a v i := by
  rw [stencil_at, stencil_at]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨_, le⟩ := Finset.mem_Icc.mp hm
  rw [h (i - m) (by omega) (by omega), h i (by omega) (by omega),
    h (i + m) (by omega) (by omega)]

end NonLocalLib.Application.S04
