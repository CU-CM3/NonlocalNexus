module

public import NonLocalLib.Core.AngularEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial identities, including the contribution of a nonzero forcing. -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Core.Angular
open Set Filter Topology Real Frequency
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {d r R : ℝ} {U V A f : ℝ → E} {P Q : ℝ → F} {G : ℝ → E → F → Prop}

def scaled (d : ℝ) (U : ℝ → E) (r : ℝ) := r^(d/2) • U r
def error (d : ℝ) (U V f : ℝ → E) (P : ℝ → F) (r : ℝ) :=
  defect d U V P r / r - flux d U f r

theorem scaled_pair (hr : 0 < r) (U V : ℝ → E) (d : ℝ) :
    flux d U V r = ⟪scaled d U r,scaled d V r⟫ := by
  rw [flux,scaled,scaled,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← Real.rpow_add hr,add_halves]

theorem scaled_mass (hr : 0 < r) (U : ℝ → E) (d : ℝ) :
    mass d U r = ‖scaled d U r‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← scaled_pair hr,flux,real_inner_self_eq_norm_sq,mass]

theorem EquationAt.scaled_deriv (h : EquationAt d G U V A f P Q r) :
    HasDerivAt (scaled d U) (scaled d V r + (d/(2*r)) • scaled d U r) r := by
  have hr := h.radius
  convert (Real.hasDerivAt_rpow_const (p:=d/2) (Or.inl hr.ne')).smul h.trace using 1
  · rfl
  rw [scaled,scaled,smul_smul,Real.rpow_sub_one hr.ne']
  congr 2
  field_simp

theorem EquationAt.radial (h : EquationAt d G U V A f P Q r)
    (hp : 0 < mass d U r) :
    RadialAt d (mass d U) (flux d U V) (error d U V f P) (scaled d U) (scaled d V) r := by
  have hr := h.radius
  refine ⟨hr,hp,scaled_mass hr _ _,scaled_pair hr _ _ _,h.mass_deriv,?_⟩
  rw [← scaled_mass hr]
  convert h.flux_deriv using 1
  rw [error,defect,balance,energy,mass]
  field_simp
  ring

/-- An estimate on the derivative, with a one-sided limit at the tip. -/
theorem from_tip {g : ℝ → ℝ} (h₀ : Tendsto g (𝓝[>] 0) (𝓝 0))
    (h : ∀ r ∈ Ioo 0 R, ∃ v, HasDerivAt g v r ∧ 0 ≤ v)
    (hr : r ∈ Ioo 0 R) : 0 ≤ g r := by
  have hmono := increasing (convex_Ioo 0 R) h
  apply le_of_tendsto h₀
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.1)]
    with x hx hxr
  exact hmono ⟨hx,lt_trans hxr hr.2⟩ hr (le_of_lt hxr)

#print axioms EquationAt.radial
#print axioms from_tip

end NonLocalLib.Core.Angular
