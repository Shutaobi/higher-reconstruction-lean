import HigherReconstruction.JJMarks
import HigherReconstruction.JJRadical
import HigherReconstruction.GZEndMarkedModel

/-!
# §7.4 the two marked k factors modulo the actual radical
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

open FiniteQuotient.Recognition PCDual.GZ.AdicRadical
local notation "a₀" => oneBlock R M
local notation "e₀" => endMark (N:=fun _ : Unit => M) a₀
variable {k : Type} [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]
  (nf : IsEmpty (Corner R M)) (hres : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (p : Character k ((C R M).A k))

variable [IsNoetherianRing R] [Module.Finite R M]

theorem kernel (x : Λ) : pair nf hres p x = 0 ↔ x ∈ radical Λ :=
  ker_radical _ (pair_detect nf hres p) x

/-- Both division rings are literally k. This requires a local character
only on the ordinary stable quotient, not any decomposition of Λ/J. -/
def factors : MarkedFactors (k:=k) e₀ where
  D _ := k
  div _ := inferInstance
  alg _ := inferInstance
  read := coordinates _ (pair_detect nf hres p) (pair_onto nf hres p)
  marked i := by
    rw [read_mk,pair_mark]
    exact congrArg (fun d : DecidableEq (Option Unit) =>
      @Pi.single (Option Unit) (fun _ => k) (fun _ => inferInstance) d i 1)
      (Subsingleton.elim _ _)

variable [IsAdicComplete (maximalIdeal R) R]

/-- Reuse the adic comparison on precisely these two vertices. -/
def augmented (roots : HHPrimitive.Block.RootCondition k) : EndAugmented (k:=k)
    (N:=fun _ : Unit => M) a₀ :=
  end_augmentation (N:=fun _ : Unit => M) a₀ hres roots (factors nf hres p)

#print axioms kernel
#print axioms factors
#print axioms augmented
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

