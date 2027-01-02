module

public import NonLocalLib.Application.I5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I5 · building the local solution operator

The limiting operator is recovered load by load. Uniform bounds give continuity,
and passing paired limits preserves symmetry.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I5

open Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical
open NonLocalLib.Core

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem assemble {C : ℝ} (A : ℕ → H →L[ℝ] H) (bound : ∀ n, ‖A n‖ ≤ C)
    (sym : ∀ n, (A n).IsSymmetric) (q : H → H)
    (lim : ∀ f, Tendsto (fun n => A n f) atTop (𝓝 (q f))) :
    ∃ S : H →L[ℝ] H, S.IsSymmetric ∧ ∀ f, S f = q f := by
  let L : H →ₗ[ℝ] H :=
    { toFun := q
      map_add' := fun f g => tendsto_nhds_unique (lim (f + g)) (by
        simpa only [map_add] using ((lim f).add (lim g)).congr'
          (show (fun n => A n f + A n g) =ᶠ[atTop] (fun n => A n (f + g)) from
            Eventually.of_forall fun n => (map_add _ _ _).symm))
      map_smul' := fun r f => by
        change q (r • f) = r • q f
        apply tendsto_nhds_unique (lim (r • f))
        simpa only [map_smul] using (lim f).const_smul r }
  have b (f : H) : ‖L f‖ ≤ C * ‖f‖ :=
    le_of_tendsto (lim f).norm (Eventually.of_forall fun n =>
      ((A n).le_opNorm f).trans (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)))
  refine ⟨L.mkContinuous C b, ?_, fun _ => rfl⟩
  intro f g
  change ⟪q f, g⟫ = ⟪f, q g⟫
  apply tendsto_nhds_unique ((lim f).inner (𝕜 := ℝ) (tendsto_const_nhds (x := g)))
  apply ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) (lim g)).congr'
  exact Eventually.of_forall fun n => (sym n f g).symm

end NonLocalLib.Application.I5
