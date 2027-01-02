module

public import NonLocalLib.Application.N2
public import NonLocalLib.Core.SourceTrace
public import NonLocalLib.Core.BondInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · the full two-endpoint volume form

All bonds of the zero extension contribute. The form starting inside the
domain is used for estimates and for testing well inside the domain.
The inverse and the state equation keep the two orientations across the
boundary. The radial profile has the second moment of the scalar Laplacian.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Isotropic BondScale BondGraph SourceForm
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ a c : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

theorem one_end_le (s : MeasurableSet Ω) (bounded : Bornology.IsBounded Ω)
    (core : Core k a c) (p : Profile E k) (h : 0 < δ)
    {u : E → ℝ} (hu : BondGraph.Admissible univ Ω False k δ u) :
    ballForm Ω u k δ ≤ form univ univ u k δ := by
  obtain ⟨x, hx⟩ := of_admissible MeasurableSet.univ p h bounded.measure_lt_top.ne hu
  have b := (source_equivalence core s p h x).1
  rwa [source_apply s p h hu hu hx hx, SourceForm.diagonal,
    form_apply MeasurableSet.univ p h hu hu hx hx, BondScale.diagonal] at b

theorem physical_symmetry (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    {A : X →L[ℝ] X} (solve : BondGraph.Solver univ Ω False k δ A) :
    A.IsSymmetric := by
  intro f g
  change ⟪A f, g⟫ = ⟪f, A g⟫
  obtain ⟨u, hu, eu⟩ := (solve f).1
  obtain ⟨v, hv, ev⟩ := (solve g).1
  rw [real_inner_comm, observation_eq s g hu.toAdmissible eu,
    observation_eq s f hv.toAdmissible ev, ← hv.equation _ hu.toAdmissible,
    ← hu.equation _ hv.toAdmissible, bilinear_inner MeasurableSet.univ p h
    hv.square hu.square hv.finite hu.finite, bilinear_inner MeasurableSet.univ p h
    hu.square hv.square hu.finite hv.finite, real_inner_comm]

variable [Nontrivial E]

theorem physical_inverses (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1,
      Estimate Ω k δ C ∧ ∃ A : X →L[ℝ] X, ‖A‖ ≤ C ∧ A.IsSymmetric ∧
        BondGraph.Solver univ Ω False k δ A := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bound⟩ := N2.volumePoincare o bounded p mono
  refine ⟨C, pos, fun δ h => ?_⟩
  have est : Estimate Ω k δ C := fun v hv => bound _ h v hv.square hv.outside hv.finite
  have pc : Poincare univ Ω False k δ C := by
    intro u hu
    have hu' := (trial_iff core o.measurableSet p h.1).mpr hu
    exact (est u hu').trans (mul_le_mul_of_nonneg_left
      (one_end_le o.measurableSet bounded core p h.1 hu) pos.le)
  obtain ⟨A, nA, sol⟩ := BondGraph.inverse MeasurableSet.univ o.measurableSet
    bounded.measure_lt_top.ne p h.1 pos.le pc
  exact ⟨est, A, nA, physical_symmetry o.measurableSet p h.1 sol, sol⟩

end NonLocalLib.Application.I5
