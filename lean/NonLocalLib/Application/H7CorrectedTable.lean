module

public import NonLocalLib.Application.H7FifthConstructive
public import NonLocalLib.Application.H7FiniteHistory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H7 · The finite history in the fully discrete estimates

In the UCL manuscript (4.6) has an unscaled current mass and an
unscaled history. Restore the coefficient of the current mass from
(1.3). The table still only needs the N prescribed entries.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth.Interval.Physical
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H7.Comparison
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace
open NonLocalLib.Application.H9Continue
open NonLocalLib.Core.SectorIntegral
open Direction Power UnitGrid Slide UnitMesh
open NonLocalLib.Application.H7Continue (b)

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {s α τ : ℝ} {N : ℕ} {w : ℕ → ℝ} {U : ℕ → X}

/-- The weak form with only the current mass coefficient corrected. -/
def TableRows (a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (i : X →ₗ[ℝ] H)
    (V : Submodule ℝ X) (α τ : ℝ) (N : ℕ) (w : ℕ → ℝ) (U : ℕ → X) : Prop :=
  (∀ j ≤ N, U j ∈ V) ∧ ∀ j < N, ∀ y ∈ V,
    b α 0 * ⟪i (U (j+1)),i y⟫ + τ^α * a (U (j+1)) y =
      ⟪finiteHistory w (i ∘ U) (j+1),i y⟫

-- claim: H7-t4-1@2
/-- The finite corrected table is equivalent to the increment equations,
even at the last level. Its unspecified final weight cancels. -/
theorem table_iff (ht : 0 < τ) (hw : ∀ j < N, w j = b α j) :
    TableRows a i V α τ N w U ↔ L1Rows a i V α τ N U := by
  rw [rows_equivalent ht]
  constructor
  · rintro ⟨hm,he⟩
    refine ⟨hm,fun j hj y hy => ?_⟩
    rw [← available_weights hw hj]
    exact he j hj y hy
  intro h
  refine ⟨h.member,fun j hj y hy => ?_⟩
  rw [available_weights hw hj]
  exact h.equation j hj y hy

-- claim: H7-t4-1@2
/-- Both data classes on the physical interval. Existence in the
increment formulation is paired with the exact row equivalence and
estimates for every solution of the corrected finite table. -/
theorem table_rates (hs : s ∈ Ioo (0:ℝ) 1) (hr : 3/4 < s) :
    ConstructiveRates hs ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ {M : ℕ} (hM : 0 < M) (τ δ α : ℝ) (N : ℕ) (w : ℕ → ℝ),
    0 < α → α < 1 → 0 < τ → 1-s ≤ δ → δ < 1/2 → (∀ j < N, w j = b α j) →
    let V := elements (grid hM) (direct hs)
    let i := interval.embed hs
    let a := interval.form hs
    let h := ((M:ℝ)⁻¹)^(2*s-1+δ)
    (∀ U, TableRows a i V α τ N w U ↔ L1Rows a i V α τ N U) ∧
    ∀ (U : ℕ → interval.domain hs), TableRows a i V α τ N w U →
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
        (∀ (v f : Pivot) (x : ℝ → Pivot),
          EllipticGraph (2*s) v f → (∀ y ∈ V, a (U 0) y = ⟪f,i y⟫) →
          Solution (2*s) α ((n:ℝ)*τ) v x →
          ‖x ((n:ℝ)*τ) - i (U n)‖ ≤ C*(τ*((n:ℝ)*τ)^(α-1) + h)*‖f‖) ∧
        (∀ (v : Pivot) (x : ℝ → Pivot),
          (∀ y ∈ V, ⟪i (U 0),i y⟫ = ⟪v,i y⟫) →
          Solution (2*s) α ((n:ℝ)*τ) v x →
          ‖x ((n:ℝ)*τ) - i (U n)‖ ≤ C*(τ/((n:ℝ)*τ) + h*((n:ℝ)*τ)^(-α))*‖v‖) := by
  obtain ⟨C,hC,he⟩ := domain_rates hs hr
  refine ⟨constructive_rates hs hr,C,hC,?_⟩
  intro M hM τ δ α N w ha ha' ht _ hd hw
  refine ⟨fun _ => table_iff ht hw,?_⟩
  intro U hu n hn hn'
  have hu' := restrict_rows ((table_iff ht hw).mp hu) hn'
  obtain ⟨h₁,h₂⟩ := he hM τ δ α n ha ha' ht hn hd.le
  exact ⟨fun v f x hv hi => h₁ v f U x hv hi hu',fun v x hi => h₂ v U x hi hu'⟩

#print axioms table_iff
#print axioms table_rates

end NonLocalLib.Application.H7.Fifth.Interval.Physical
