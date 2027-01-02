module

public import NonLocalLib.Application.S01PlateauMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · convergence under two distinct approximation criteria

The smooth-test class is dense for the unmodified pair energy. A family
containing continuous affine interpolants can use Lipschitz error control.
Cellwise constants may be discontinuous. Their errors need only be uniformly
small on each fixed test, with a reciprocal cutoff scale entering the bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open MeasureTheory JumpForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {B : Family H} {c : ℝ} {f : StrongDual ℝ H} {J : H →L[ℝ] Space μ}
    {K : X × X → ℝ} {a : ℕ → ℝ}
local notation "ν" => μ.prod μ
variable {ρ : X × X → ℝ} {R : ℕ → ℝ} {d : ℕ} {A D : ℝ}

/-- Interpolation error in differences on each fixed test. -/
def LinearTests (J : H →L[ℝ] Space μ) (T : Set H) (ρ : X × X → ℝ)
    (W : ℕ → Submodule ℝ H) : Prop :=
  ∀ v ∈ T, ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ w ∈ W n, ∀ᵐ z ∂ν,
      (J (w - v) z.1 - J (w - v) z.2) ^ 2 ≤ L n ^ 2 * ρ z ^ 2

/-- Uniform approximation on each fixed test, allowing jumps at faces. -/
def CellTests (J : H →L[ℝ] Space μ) (T : Set H) (h : ℕ → ℝ)
    (W : ℕ → Submodule ℝ H) : Prop :=
  ∀ v ∈ T, ∃ L : ℝ, ∀ᶠ n in atTop, ∃ w ∈ W n, ∀ᵐ x ∂μ, |J w x - J v x| ≤ L * h n

omit [IsFiniteMeasure μ] in
theorem two_point {u v : H} {L : ℝ} (e : ∀ᵐ x ∂μ, |J u x - J v x| ≤ L) :
    ∀ᵐ z ∂ν, (J (u - v) z.1 - J (u - v) z.2) ^ 2 ≤ (2 * L) ^ 2 := by
  have a : ∀ᵐ x ∂μ, |J (u - v) x| ≤ L := by
    rw [map_sub]
    filter_upwards [e, Lp.coeFn_sub (J u) (J v)] with x h eq
    rw [eq]
    exact h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a, Measure.quasiMeasurePreserving_snd.ae a]
    with z hx hy
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (two_mul L).symm)

-- claim: S01-result-2@2
/-- Theorems 3.10–3.11 with explicit interpolation and density hypotheses.
The original integral problem has a unique weak solution. All cofinal
cutoff paths work under Lipschitz approximation on the test class. For
uniform first-order cell errors, it suffices that h times the reciprocal
cutoff tends to zero. -/
theorem cutoff_convergence [CompleteSpace H] (p : Capped J K a B c)
    (m : Integrable (moment ρ K) ν) (f : StrongDual ℝ H)
    (T : Set H) (tests : CoreTests J K T) :
    ∃ u, Physical J K f u ∧ (∀ v, Physical J K f v → v = u) ∧
      ∀ r : ℕ → ℕ, Tendsto r atTop atTop → ∀ (W : ℕ → Submodule ℝ H) (y : ℕ → H),
        (∀ n, Trial B f (r n) (W n) (y n)) →
        (LinearTests J T ρ W → Tendsto y atTop (𝓝 u)) ∧
        (∀ (R : ℕ → ℝ) (d : ℕ) (A D : ℝ), Scale μ ρ a R d A D →
          ∀ h : ℕ → ℝ, CellTests J T h W → Tendsto (fun n => h n * R (r n)) atTop (𝓝 0) →
            Tendsto y atTop (𝓝 u)) := by
  obtain ⟨u, _, hu, _⟩ := p.rise.limit f
  have sol := p.identify.mp hu
  refine ⟨u, sol, fun v hv => p.rise.unique (p.identify.mpr hv) hu, ?_⟩
  intro r path W y disc
  constructor
  · intro lin
    apply p.core_limit tests sol path disc
    intro v hv ε he
    obtain ⟨L, zero, approx⟩ := lin v hv
    have small : Tendsto (fun n => L n ^ 2 * ∫ z, moment ρ K z ∂ν) atTop (𝓝 0) := by
      simpa using (zero.pow 2).mul_const (∫ z, moment ρ K z ∂ν)
    filter_upwards [approx, small.eventually (gt_mem_nhds he)] with n e hn
    obtain ⟨w, hw, err⟩ := e
    exact ⟨w, hw, (p.linear_error m _ _ err).trans hn.le⟩
  · intro R d A D sc h cells joint
    apply p.core_limit tests sol path disc
    intro v hv ε he
    obtain ⟨L, approx⟩ := cells v hv
    have small : Tendsto (fun n => (2 * (L * h n) * R (r n)) ^ 2 *
        (D * A + ∫ z, moment ρ K z ∂ν)) atTop (𝓝 0) := by
      simpa [mul_assoc] using ((joint.const_mul (2 * L)).pow 2).mul_const
          (D * A + ∫ z, moment ρ K z ∂ν)
    filter_upwards [approx, small.eventually (gt_mem_nhds he)] with n e hn
    obtain ⟨w, hw, err⟩ := e
    exact ⟨w, hw, (p.constant_error sc m _ _ (two_point err)).trans hn.le⟩

#print axioms cutoff_convergence

end NonLocalLib.Application.S01
