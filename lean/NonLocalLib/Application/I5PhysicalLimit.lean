module

public import NonLocalLib.Application.I5PhysicalGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · strong Poisson limit for fixed sources

First pass to a cluster point against a fixed smooth interior test. Its
support margin eventually removes the exterior starting points. Uniqueness
uses the specified Dirichlet density property. No convergence for moving
tests or convergence of the inverses is assumed.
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

variable {r : ℕ → ℝ} {u : ℕ → E → ℝ}

theorem physical_cluster {f : X} (core : Core k a c) (o : IsOpen Ω)
    (bounded : Bornology.IsBounded Ω) (p : Profile E k)
    (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (weak : ∀ n, Weak univ Ω False k (r n) f (u n))
    {g : X} (regular : FirstOrder univ g) (out : ∀ᵐ x ∂volume, x ∉ Ω → g x = 0)
    (hg : MapClusterPt g atTop (fun n => (weak n).square.asLp)) : Poisson Ω f g := by
  refine ⟨regular, out, fun v smooth compact inside => ?_⟩
  obtain ⟨M, b⟩ := Horizon.bounds smooth compact
  obtain ⟨σ, m⟩ := Regional.margin o compact inside
  have eq : ∀ᶠ n in atTop, sourceBilinear Ω k (r n) (u n) v = ∫ x in Ω, f x * v x := by
    filter_upwards [lim.eventually (gt_mem_nhds m.pos)] with n hn
    have hv := (trial_iff core o.measurableSet p (pos n)).mp
      (smooth_trial o.measurableSet p b (pos n) compact inside)
    exact (source_eq_full o.measurableSet p m (pos n) hn (weak n).square hv.square
      (weak n).finite hv.finite).trans ((weak n).equation v hv)
  obtain ⟨ψ, hψ, conv⟩ := hg.tendsto_subseq
  have tr (n : ℕ) : Trial Ω k ((r ∘ ψ) n) ((u ∘ ψ) n) :=
    (trial_iff core o.measurableSet p (pos (ψ n))).mpr (weak (ψ n)).toAdmissible
  have step := test_limit core o bounded p smooth compact inside (fun n => pos (ψ n))
    (lim.comp hψ.tendsto_atTop) tr conv
  exact tendsto_nhds_unique step (tendsto_const_nhds.congr'
    ((hψ.tendsto_atTop.eventually eq).mono fun _ e => e.symm))

variable [Nontrivial E]

theorem physical_fixed (core : Core k a c) (o : IsOpen Ω)
    (bounded : Bornology.IsBounded Ω) (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (trace : TraceDensity Ω) {C : ℝ} (hc : 0 ≤ C) (est : ∀ n, Estimate Ω k (r n) C)
    (A : ℕ → X →L[ℝ] X) (bound : ∀ n, ‖A n‖ ≤ C)
    (solve : ∀ n, BondGraph.Solver univ Ω False k (r n) (A n)) (f : X) :
    ∃ g : X, Poisson Ω f g ∧ (∀ q, Poisson Ω f q → q = g) ∧
      Tendsto (fun n => A n f) atTop (𝓝 g) := by
  choose u weak eq using fun n => (solve n f).1
  have rep (n : ℕ) : A n f = (weak n).square.asLp := lp_eq (weak n).square (eq n)
  have energy (n : ℕ) : ballForm Ω (u n) k (r n) ≤ ‖f‖ * (C * ‖f‖) := by
    apply (one_end_le o.measurableSet bounded core p (pos n) (weak n).toAdmissible).trans
    rw [← BondScale.diagonal, (weak n).equation _ (weak n).toAdmissible,
      ← observation_eq o.measurableSet f (weak n).toAdmissible (eq n)]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm f (A n f))).trans
      (mul_le_mul_of_nonneg_left (((A n).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))) (norm_nonneg _))
  obtain ⟨compact, reg⟩ := N2.volumeCompact o bounded p mono r pos lim u
    (fun n => (weak n).square) (fun n => (weak n).outside)
    (fun n => density_integrable o.measurableSet p (pos n) (weak n).square (weak n).finite)
    energy
  have h : CompactAlong (fun n => (weak n).square.asLp) {g | Poisson Ω f g} :=
    along compact (fun g hg => physical_cluster core o bounded p pos lim weak
      (reg g hg).1 (reg g hg).2 hg)
  obtain ⟨ψ, g, _, hg, _⟩ := h id tendsto_id
  have unique (q : X) (hq : Poisson Ω f q) : q = g :=
    hq.unique hg core o bounded p pos lim hc est trace
  refine ⟨g, hg, unique, ?_⟩
  simp_rw [rep]
  exact h.tendsto_of_unique g (Poisson Ω f)
    (fun _ _ _ hq _ => hq) (fun q _ => unique q)

end NonLocalLib.Application.I5
