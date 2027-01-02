module

public import NonLocalLib.Application.P5UnitProbe
public import NonLocalLib.Core.Horizon
import Mathlib.Tactic.Ring

/-!
# P5 · The projected Hessian on an arbitrary test

We contract the four angular factors before taking a small-horizon limit.
Both mixed derivatives appear separately, so the computation does not
rely on a tacit symmetry convention.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5.Probe

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

open Directional Isotropic Laplacian Module
open scoped ContDiff

variable {d : ℕ} {g : ℝ → ℝ} {v : Space d → ℝ} {M h : ℝ}

def angle (e a z : Space d) := ⟪e,z⟫ * ⟪a,z⟫ / ‖z‖ ^ 2

def navierEntry (v : Space d → ℝ) (x e a : Space d) :=
  ⟪e,a⟫ * Δ v x + fderiv ℝ (fderiv ℝ v) x e a + fderiv ℝ (fderiv ℝ v) x a e

theorem expand_bilinear {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Space d))
    (D : Space d →ₗ[ℝ] Space d →ₗ[ℝ] ℝ) (x y : Space d) :
    D x y = ∑ i, ∑ j, (⟪x,b i⟫ * ⟪y,b j⟫) * D (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [real_inner_comm x, real_inner_comm y]
    ring

theorem trace_entry (p : Profile (Space d) g) (v : Space d → ℝ) (x e a : Space d) :
    (∫ z, angle e a z * (g ‖z‖ * quad v x z)) * ((d:ℝ) + 2) = navierEntry v x e a := by
  let b := stdOrthonormalBasis ℝ (Space d)
  let D := (fderiv ℝ (fderiv ℝ v) x).toLinearMap₁₂
  let F (i j : Fin (finrank ℝ (Space d))) (z : Space d) :=
    four g e a (b i) (b j) z * D (b i) (b j)
  have hi (i j) : Integrable (F i j) := (p.integrable_four e a (b i) (b j)).mul_const _
  have split (z : Space d) : angle e a z * (g ‖z‖ * quad v x z) = ∑ i, ∑ j, F i j z := by
    rw [quad, iteratedFDeriv_two_apply]
    change angle e a z * (g ‖z‖ * D z z) = _
    rw [expand_bilinear b D z]
    simp only [Finset.mul_sum,F,four,angle]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [real_inner_comm z (b i),real_inner_comm z (b j)]
      ring
  have cross (i j) :
      (∫ z, F i j z) * ((d:ℝ) + 2) =
        ⟪e,a⟫ * ⟪b i,b j⟫ * D (b i) (b j) +
        (⟪e,b i⟫ * ⟪a,b j⟫) * D (b i) (b j) +
        (⟪a,b i⟫ * ⟪e,b j⟫) * D (b i) (b j) := by
    have h := p.fourth e a (b i) (b j)
    have hd : (d:ℝ) + 2 = (finrank ℝ (Space d):ℝ) + 2 := by rw [finrank_euclideanSpace_fin]
    unfold F
    rw [hd, integral_mul_const, mul_right_comm, h,add_mul,add_mul]
  have tr (i) : (∑ j, ⟪e,a⟫ * ⟪b i,b j⟫ * D (b i) (b j)) = ⟪e,a⟫ * D (b i) (b i) := by
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,mul_one]
    · intro j _ hji
      rw [b.orthonormal.inner_eq_zero hji.symm,mul_zero,zero_mul]
    · simp
  simp_rw [split]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), Finset.sum_mul,cross,
    Finset.sum_add_distrib,tr]
  rw [← Finset.mul_sum,← expand_bilinear,← expand_bilinear,navierEntry,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
  simp_rw [iteratedFDeriv_two_apply]
  rfl

#print axioms trace_entry

end NonLocalLib.Application.P5.Probe
