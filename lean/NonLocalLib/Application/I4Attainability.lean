module

public import NonLocalLib.Application.I4SupportGap

/-!
# I4 · Exact criterion for a supported exterior target

Published Theorem 2 and Lemma 3.3. State the exact trial-space
criterion with the support hypothesis on the full complement. This
also separates failure of convergence from failure of uniqueness.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I4.Exterior

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open FourierTransform TemperedDistribution Real
open scoped SchwartzMap ComplexConjugate ContDiff
open RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality
variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

-- claim: I4-t2@2
/-- A distribution supported in the closed domain is distinguished
by its exterior observation. The strong regularization procedure works
exactly on the closure of the smooth interior tests. -/
theorem trial_criterion [NeZero n] (hs : 0 < s) (hl : s < 1) (ho : IsOpen W)
    (hne : W.Nonempty) (hd : Disjoint (closure U) (closure W)) (v : Data X)
    (hv : Off (realize s v) (closure U)ᶜ) :
    (∀ u : Data X, Off (realize s u) (closure U)ᶜ →
      observe s W u = observe s W v → u = v) ∧
    (∀ a > 0, ∃! w, IsMinOn (objective s U W v a) Set.univ w) ∧
    ((∃ w : ℝ → space s U, (∀ a > 0, IsMinOn (objective s U W v a) Set.univ (w a)) ∧
      Tendsto (fun a => (w a : Data X)) (𝓝[>] 0) (𝓝 v)) ↔ v ∈ space s U) ∧
    (∀ w : ℝ → space s U, (∀ a > 0, IsMinOn (objective s U W v a) Set.univ (w a)) →
      (Tendsto (fun a => (w a : Data X)) (𝓝[>] 0) (𝓝 v) ↔ v ∈ space s U)) := by
  have hw : W ⊆ (closure U)ᶜ :=
    fun _ hx hu => disjoint_left.mp hd hu (subset_closure hx)
  have restrict (u : Data X) (h : Off (realize s u) (closure U)ᶜ) : Off (realize s u) W :=
    fun φ hc ht => h φ hc (ht.trans hw)
  obtain ⟨hi,hm,hr⟩ := reconstruction hs hl ho hne (hd.mono subset_closure subset_closure)
    v (restrict v hv)
  refine ⟨fun u hu => hi u (restrict u hu),hm,?_,hr⟩
  constructor
  · rintro ⟨w,h,h'⟩
    exact (hr w h).mp h'
  intro h
  have hex : ∀ a : ℝ, ∃ w : space s U, 0 < a → IsMinOn (objective s U W v a) univ w := by
    intro a
    by_cases ha : 0 < a
    · obtain ⟨w,hw'⟩ := (hm a ha).exists
      exact ⟨w,fun _ => hw'⟩
    exact ⟨0,fun h' => (ha h').elim⟩
  choose w hw' using hex
  exact ⟨w,hw',(hr w hw').mpr h⟩

#print axioms trial_criterion

end NonLocalLib.Application.I4.Exterior
