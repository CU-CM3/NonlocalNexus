module

public import NonLocalLib.Application.B2EnergyGraph
public import NonLocalLib.Application.B2Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# B2 · The matched-interface energy and its first variation

Tao, Tian and Du, pp. 1064–1065, (4.1)–(4.3). On the local side
D is the gradient. The nonlocal side uses the integral over the actual
bond graph. A fixed shift and a load correction allow the auxiliary
formulation. The identity of first variations requires no trace lift.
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

variable {X Z H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def jointEnergy (D : X →L[ℝ] Z) (l : StrongDual ℝ X)
    (F : StrongDual ℝ (State Ω q)) (a : State Ω q) (x : X) (y : State Ω q) :=
  ‖D x‖ ^ 2 / 2 + ‖G Ω q (y - a)‖ ^ 2 / 2 - l x - F y

def jointResidual (D : X →L[ℝ] Z) (l : StrongDual ℝ X)
    (F : StrongDual ℝ (State Ω q)) (a : State Ω q) (x : X) (y : State Ω q)
    (v : X) (w : State Ω q) :=
  ⟪D x,D v⟫ + ⟪G Ω q (y - a),G Ω q w⟫ - (l v + F w)

theorem variation (D : X →L[ℝ] Z) (l : StrongDual ℝ X)
    (F : StrongDual ℝ (State Ω q)) (a : State Ω q) (x : X) (y : State Ω q)
    (v : X) (w : State Ω q) (t : ℝ) :
    jointEnergy D l F a (x + t • v) (y + t • w) - jointEnergy D l F a x y =
      t * jointResidual D l F a x y v w +
      t ^ 2 * ((‖D v‖ ^ 2 + ‖G Ω q w‖ ^ 2) / 2) := by
  unfold jointEnergy jointResidual
  rw [show y + t • w - a = y - a + t • w by abel]
  simp only [map_add,map_smul,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,smul_eq_mul]
  ring

theorem scalar_minimum (b c : ℝ) (hc : 0 ≤ c) :
    (∀ t : ℝ, 0 ≤ t * b + t ^ 2 * c) ↔ b = 0 := by
  constructor
  · intro h
    have hp : 0 < c + 1 := by positivity
    have hu := h (-b / (c + 1))
    field_simp at hu
    nlinarith [sq_nonneg b,mul_nonneg hc (sq_nonneg b)]
  rintro rfl t
  rw [mul_zero,zero_add]
  exact mul_nonneg (sq_nonneg _) hc

def Matches (V : Submodule ℝ X) (W : Submodule ℝ (State Ω q))
    (T : X →L[ℝ] H) (U : State Ω q →L[ℝ] H) (v : X) (w : State Ω q) :=
  v ∈ V ∧ w ∈ W ∧ T v = U w

theorem Matches.scale {V : Submodule ℝ X} {W : Submodule ℝ (State Ω q)}
    {T : X →L[ℝ] H} {U : State Ω q →L[ℝ] H} {v : X} {w : State Ω q}
    (h : Matches V W T U v w) (t : ℝ) : Matches V W T U (t • v) (t • w) := by
  exact ⟨V.smul_mem t h.1,W.smul_mem t h.2.1,by rw [map_smul,map_smul,h.2.2]⟩

theorem joint_variation (D : X →L[ℝ] Z) (l : StrongDual ℝ X)
    (F : StrongDual ℝ (State Ω q)) (a : State Ω q) (x : X) (y : State Ω q)
    (V : Submodule ℝ X) (W : Submodule ℝ (State Ω q))
    (T : X →L[ℝ] H) (U : State Ω q →L[ℝ] H) :
    (∀ v w, Matches V W T U v w →
      jointEnergy D l F a x y ≤ jointEnergy D l F a (x+v) (y+w)) ↔
      ∀ v w, Matches V W T U v w → jointResidual D l F a x y v w = 0 := by
  constructor
  · intro min v w hw
    apply (scalar_minimum _ ((‖D v‖ ^ 2 + ‖G Ω q w‖ ^ 2)/2) (by positivity)).mp
    intro t
    rw [← variation]
    exact sub_nonneg.mpr (min _ _ (hw.scale t))
  intro hz v w hw
  have he := variation D l F a x y v w 1
  rw [hz v w hw,one_smul,one_smul] at he
  apply sub_nonneg.mp
  rw [he,mul_zero,zero_add]
  positivity

#print axioms joint_variation

end NonLocalLib.Application.B2
