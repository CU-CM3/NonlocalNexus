module

public import NonLocalLib.Application.S01EuclideanCutoff
public import NonLocalLib.Application.S01VertexDifferences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S01 · interpolated and sampled trial functions

The homogeneous volume constraint is part of the common Hilbert space.
Trial functions need only exist for each fixed test on sufficiently fine
meshes. The cutoff indices may follow any cofinal sequence.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S01

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open MeasureTheory JumpForm Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {a R : ℕ → ℝ} {A : ℝ}

local notation "ν" => μ.prod μ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : Family H} {c : ℝ} {f : StrongDual ℝ H} {J : H →L[ℝ] Space μ}
    {K : E × E → ℝ} {T : Set H} {h : ℕ → ℝ} {W : ℕ → Submodule ℝ H}

/-- Test functions have uniformly controlled Taylor remainders. The trial
space contains their continuous interpolants with shape control along
subdivided segments. -/
def Nodes (J : H →L[ℝ] Space μ) (T : Set H) (h : ℕ → ℝ)
    (W : ℕ → Submodule ℝ H) : Prop :=
  ∀ v ∈ T, ∃ (F : E → ℝ) (M C : ℝ), ⇑(J v) =ᵐ[μ] F ∧ 0 ≤ M ∧ Remainder F M ∧
    ∀ᶠ n in atTop, ∃ w ∈ W n, ∃ G : E → ℝ, ⇑(J w) =ᵐ[μ] G ∧
      ∀ᵐ z ∂ν, Chain F G (h n) C z.1 z.2

/-- A sampled test at each point agrees with some test value within one
mesh diameter. A constant value per cell chosen at one node suffices. -/
def Samples (J : H →L[ℝ] Space μ) (T : Set H) (h : ℕ → ℝ)
    (W : ℕ → Submodule ℝ H) : Prop :=
  ∀ v ∈ T, ∃ (F : E → ℝ) (L : ℝ), ⇑(J v) =ᵐ[μ] F ∧ 0 ≤ L ∧
    (∀ x y, |F x - F y| ≤ L * dist x y) ∧
    ∀ᶠ n in atTop, ∃ w ∈ W n, ∀ᵐ x ∂μ, ∃ y, dist y x ≤ h n ∧ J w x = F y

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
theorem Nodes.linear (nodes : Nodes J T h W) (zero : Tendsto h atTop (𝓝 0)) :
    LinearTests J T (fun z : E × E => dist z.1 z.2) W := by
  intro v hv
  obtain ⟨F, M, C, vF, pos, rem, app⟩ := nodes v hv
  refine ⟨fun n => M * (C + 1) * h n, by simpa using zero.const_mul (M * (C + 1)), ?_⟩
  filter_upwards [app] with n hn
  obtain ⟨w, hw, G, wG, chain⟩ := hn
  refine ⟨w, hw, ?_⟩
  have eq : ⇑(J (w - v)) =ᵐ[μ] fun x => G x - F x := by
    rw [map_sub]
    filter_upwards [wG, vF, Lp.coeFn_sub (J w) (J v)] with x a b e
    exact e.trans (congrArg₂ (· - ·) a b)
  filter_upwards [chain, Measure.quasiMeasurePreserving_fst.ae eq,
    Measure.quasiMeasurePreserving_snd.ae eq] with z e a b
  rw [a, b, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (e.estimate rem pos) 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
theorem Samples.constant (samp : Samples J T h W) : CellTests J T h W := by
  intro v hv
  obtain ⟨F, L, vF, pos, lip, app⟩ := samp v hv
  refine ⟨L, ?_⟩
  filter_upwards [app] with n hn
  obtain ⟨w, hw, err⟩ := hn
  refine ⟨w, hw, ?_⟩
  filter_upwards [err, vF] with x e a
  obtain ⟨y, near, b⟩ := e
  rw [a, b]
  exact (lip _ _).trans (mul_le_mul_of_nonneg_left near pos)

-- claim: S01-result-2@2
/-- The original integral problem and both paths in Theorems 3.10–3.11.
Use explicit nodal and sampling conditions on the dense tests. The first
path permits every rate of refinement. The second uses the height bound
associated to (3.13)–(3.14) and requires the mesh times the reciprocal
cutoff distance to tend to zero as a sufficient condition. -/
theorem mesh_comparison [CompleteSpace H] (dom : μ ≤ volume) (p : Capped J K a B c)
    (m : Integrable (moment (fun z : E × E => dist z.1 z.2) K) ν)
    (f : StrongDual ℝ H) (tests : CoreTests J K T)
    (zero : Tendsto h atTop (𝓝 0)) {r : ℕ → ℕ} (path : Tendsto r atTop atTop) :
    ∃ u, Physical J K f u ∧ (∀ v, Physical J K f v → v = u) ∧
      ∀ (W : ℕ → Submodule ℝ H) (y : ℕ → H), (∀ n, Trial B f (r n) (W n) (y n)) →
        (Nodes J T h W → Tendsto (fun n => J (y n)) atTop (𝓝 (J u))) ∧
        (∀ (R : ℕ → ℝ) (A s : ℝ), 0 ≤ A → s ≤ 1 → (∀ n, 1 ≤ R n) →
          (∀ n, a n ≤ A * R n ^ ((finrank ℝ E : ℝ) + 2 * s)) →
          Samples J T h W → Tendsto (fun n => h n * R (r n)) atTop (𝓝 0) →
          Tendsto (fun n => J (y n)) atTop (𝓝 (J u))) := by
  obtain ⟨u, hu, uniq, bound⟩ := cutoff_convergence p m f T tests
  refine ⟨u, hu, uniq, ?_⟩
  intro W y disc
  obtain ⟨lin, cell⟩ := bound r path W y disc
  constructor
  · intro nodes
    exact J.continuous.continuousAt.tendsto.comp (lin (nodes.linear zero))
  · intro R A s hA hs hr cap samp joint
    have sc := euclidean_scale dom hA hs hr cap
    exact J.continuous.continuousAt.tendsto.comp (cell _ _ _ _ sc h samp.constant joint)

#print axioms mesh_comparison

end NonLocalLib.Application.S01
