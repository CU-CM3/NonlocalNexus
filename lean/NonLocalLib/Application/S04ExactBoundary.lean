module

public import NonLocalLib.Application.S04TraceInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S04 · equivalence with a finite window and two contour traces

The retained data are stored by zero extension on [−N−M,N+M]. A retained
row only reads ghost sites at most M steps beyond this window. The two
frequency polynomials depend solely on the retained data.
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

/-- On either side of the window use the corresponding unit-circle integral. -/
def readSite (N M : ℕ) (a : ℕ → ℝ) (q : ℝ → Grid) (t : ℝ) (j : ℤ) :=
  if (↑(N + M) : ℤ) < j then ghost N M a q true t j
  else if j < -(↑(N + M) : ℤ) then ghost N M a q false t j else q t j

theorem read_pad {q : ℝ → Grid} (hq : ContinuousOn q (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (b : keep (N + M) (q t) = q t) (j : ℤ) :
    readSite N M a q t j =
      pad (N + M) (q t) (fun s => trace N (stencil M a) q s t) j := by
  by_cases hi : window (N + M) j
  · rw [pad_at _ _ _ hi, readSite, ite_eq_right (not_lt_of_ge hi.2),
      ite_eq_right (not_lt_of_ge hi.1)]
  have z : q t j = 0 := calc
    _ = keep (N + M) (q t) j := by rw [b]
    _ = 0 := by rw [keep, crop_at, ite_eq_right hi]
  simp only [readSite, inversion_at _ hq ht, pad, front, crop_at, FunLike.coe_add,
    FunLike.coe_sub, Pi.add_apply, Pi.sub_apply, z]
  split_ifs <;> simp [window, inside, outward] at * <;> omega

/-- Equations on the retained rows with a finite polynomial at each
frequency and a causal time integral. Values of q outside the window are zero. -/
def Exact (M N : ℕ) (a : ℕ → ℝ) (x : Grid) (T : ℝ) (q : ℝ → Grid) : Prop :=
  q 0 = x ∧ (∀ t ∈ Icc 0 T, keep (N + M) (q t) = q t) ∧
    ∀ t ∈ Icc 0 T, ∃ b : Grid, HasDerivWithinAt q b (Icc 0 T) t ∧
      ∀ i, b i = if window (N + M) i then
        ∑ m ∈ Finset.Icc 1 M, a m •
          (readSite N M a q t (i - m) - 2 * q t i + readSite N M a q t (i + m)) else 0

theorem exact_iff {x : Grid} {q : ℝ → Grid} : Exact M N a x T q ↔ Cut M N a x T q := by
  have rows (cont : ContinuousOn q (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T)
      (supp : keep (N + M) (q t) = q t) (i : ℤ) :
      reduced (N + M) (stencil M a) (q t) (fun s => trace N (stencil M a) q s t) i =
        if window (N + M) i then
          ∑ m ∈ Finset.Icc 1 M, a m •
            (readSite N M a q t (i - m) - 2 * q t i + readSite N M a q t (i + m)) else 0 := by
    rw [reduced, keep, crop_at]
    split
    next hi =>
      rw [stencil_at]
      simp_rw [read_pad cont ht supp, pad_at _ _ _ hi]
    · rfl
  constructor
  · rintro ⟨init, supp, h⟩
    have cont : ContinuousOn q (Icc 0 T) := by
      intro t ht
      obtain ⟨_, d, _⟩ := h t ht
      exact d.continuousWithinAt
    refine ⟨init, supp, ?_⟩
    intro t ht
    obtain ⟨b, d, eq⟩ := h t ht
    have e : b = reduced (N + M) (stencil M a) (q t)
        (fun s => trace N (stencil M a) q s t) :=
      lp.ext (funext fun i => (eq i).trans (rows cont t ht (supp t ht) i).symm)
    rwa [← e]
  · intro h
    exact ⟨h.1, h.2.1, fun t ht => ⟨_, h.2.2 t ht, rows h.continuous t ht (h.2.1 t ht)⟩⟩

-- claim: S04-result-1@2
/-- Equations (22)–(24) and (36)–(40). Restriction gives the exact
finite-window evolution with contour memory. Every such solution has
a unique whole-line extension on the interval, given by the two inverse
transforms on exterior sites. No contour quadrature or time stepping. -/
theorem exact_boundary (M N : ℕ) (a : ℕ → ℝ) (T : ℝ) (x : Grid) (hx : keep N x = x) :
    (∃ u, Whole (stencil M a) x T u) ∧
    (∀ u, Whole (stencil M a) x T u → Exact M N a x T (fun t => keep (N + M) (u t))) ∧
    (∀ q, Exact M N a x T q →
      Whole (stencil M a) x T (reconstruct N (stencil M a) q) ∧
      ∀ u, Whole (stencil M a) x T u →
        EqOn (reconstruct N (stencil M a) q) u (Icc 0 T) ∧
        EqOn (fun t => keep (N + M) (u t)) q (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, ∀ s i, beyond N s i → ghost N M a q s t i = u t i) ∧
    ∀ (z : Grid) (s : Bool) (θ : Turn),
      boundary N M a s θ (keep (N + M) z) = boundary N M a s θ z := by
  obtain ⟨⟨u, hu, _⟩, forward, back⟩ := discrete_equivalence M a hx T
  refine ⟨⟨u, hu⟩, fun v hv => exact_iff.mpr (forward v hv), ?_, ?_⟩
  · intro q hq
    have h := exact_iff.mp hq
    obtain ⟨lift, unique⟩ := back _ h
    refine ⟨lift, ?_⟩
    intro v hv
    obtain ⟨eq, ev⟩ := unique _ hv
    refine ⟨eq, ev, ?_⟩
    intro t ht s i hi
    have tr : trace N (stencil M a) q s t = tailMap N s (v t) := by
      apply Eq.trans _ (hv.trace_eq hx s ht).symm
      exact response_congr _ _ (show EqOn (fun r => edge N s (stencil M a) (q r))
        (fun r => edge N s (stencil M a) (keep (N + M) (v r))) (Icc 0 T) from
          fun r hr => congrArg _ (ev hr).symm) ht
    rw [inversion_at s h.continuous ht, tr, tailMap, crop_at, ite_eq_left hi]
  · intro z s θ
    rw [← edge_polynomial, ← edge_polynomial, edge_keep]

#print axioms exact_boundary

end NonLocalLib.Application.S04
