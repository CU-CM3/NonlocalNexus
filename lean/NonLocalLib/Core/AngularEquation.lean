module

public import NonLocalLib.Core.Frequency
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The weak angular equation tested against the trace and its radial derivative. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.Angular
open Set Filter Topology Real Frequency
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {d r R : ℝ} {U V A f : ℝ → E} {P Q : ℝ → F} {G : ℝ → E → F → Prop}

/-- G records the admissible angular tests together with their gradients.
The radial derivative is required to be admissible even at a change
of the condition on the equator. The angular operator may be unbounded. -/
structure EquationAt (d : ℝ) (G : ℝ → E → F → Prop) (U V A f : ℝ → E)
    (P Q : ℝ → F) (r : ℝ) : Prop where
  radius : 0 < r
  trace : HasDerivAt U (V r) r
  normal : HasDerivAt V (A r) r
  gradient : HasDerivAt P (Q r) r
  test : G r (U r) (P r)
  variation : G r (V r) (Q r)
  weak : ∀ w z, G r w z →
    r^2 * ⟪w,A r⟫ + d*r*⟪w,V r⟫ = ⟪z,P r⟫ + r^2 * ⟪w,f r⟫

def mass (d : ℝ) (U : ℝ → E) (r : ℝ) := r^d * ‖U r‖^2
def flux (d : ℝ) (U V : ℝ → E) (r : ℝ) := r^d * ⟪U r,V r⟫
def energy (d : ℝ) (V : ℝ → E) (P : ℝ → F) (r : ℝ) :=
  r^d * (‖V r‖^2 + ‖P r‖^2/r^2)
def balance (d : ℝ) (V : ℝ → E) (P : ℝ → F) (r : ℝ) :=
  r^d * (r*‖V r‖^2 - ‖P r‖^2/r)
def defect (d : ℝ) (U V : ℝ → E) (P : ℝ → F) (r : ℝ) :=
  balance d V P r + (d-1)*flux d U V r

theorem EquationAt.mass_deriv (h : EquationAt d G U V A f P Q r) :
    HasDerivAt (mass d U) (d/r * mass d U r + 2*flux d U V r) r := by
  have hr := h.radius
  convert (Real.hasDerivAt_rpow_const (p:=d) (Or.inl hr.ne')).mul h.trace.norm_sq using 1
  · rfl
  rw [mass,flux,Real.rpow_sub_one hr.ne']
  field_simp

theorem EquationAt.flux_deriv (h : EquationAt d G U V A f P Q r) :
    HasDerivAt (flux d U V) (energy d V P r + flux d U f r) r := by
  have hr := h.radius
  have hb := h.weak _ _ h.test
  rw [real_inner_self_eq_norm_sq] at hb
  convert (Real.hasDerivAt_rpow_const (p:=d) (Or.inl hr.ne')).mul
    (h.trace.inner ℝ h.normal) using 1
  · rfl
  rw [energy,flux,Real.rpow_sub_one hr.ne',real_inner_self_eq_norm_sq]
  field_simp
  linear_combination -hb

theorem EquationAt.balance_deriv (h : EquationAt d G U V A f P Q r) :
    HasDerivAt (balance d V P)
      ((1-d)*energy d V P r + 2*r*flux d V f r) r := by
  have hr := h.radius
  have hb := h.weak _ _ h.variation
  rw [real_inner_self_eq_norm_sq,real_inner_comm (P r)] at hb
  convert (Real.hasDerivAt_rpow_const (p:=d) (Or.inl hr.ne')).mul
    (((hasDerivAt_id' r).mul h.normal.norm_sq).sub
      (h.gradient.norm_sq.div (hasDerivAt_id' r) hr.ne')) using 1
  · rfl
  simp only [energy,flux,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Real.rpow_sub_one hr.ne']
  field_simp
  linear_combination -2*r * hb

theorem EquationAt.defect_deriv (h : EquationAt d G U V A f P Q r) :
    HasDerivAt (defect d U V P)
      ((d-1)*flux d U f r + 2*r*flux d V f r) r := by
  convert h.balance_deriv.add (h.flux_deriv.const_mul (d-1)) using 1
  · rfl
  ring

#print axioms EquationAt.flux_deriv
#print axioms EquationAt.defect_deriv

end NonLocalLib.Core.Angular
