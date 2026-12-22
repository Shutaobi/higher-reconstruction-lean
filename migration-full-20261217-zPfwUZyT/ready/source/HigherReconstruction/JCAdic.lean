import HigherReconstruction.JCGrid
import HigherReconstruction.JTTopology
import HigherReconstruction.PCBarView
import HigherReconstruction.PCSmallJets

/-!
# Recover the complete coefficient module from its continuous dual
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]

open HigherReconstruction.CompletedBarFiniteAdic
open HigherReconstruction.CompletedBarFiniteRingJets
open HigherReconstruction.CompletedBarFiniteModuleJets
namespace Canonical
variable (k R Λ) (I : Ideal R)
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000


abbrev Test := ChartTest.probes (moduleChart k R Λ I)

abbrev evaluate : Λ →ₗ[k] Dual k (Test k R Λ I) := ChartTest.ev (Test k R Λ I)

theorem continuous_iff (l : Dual k Λ) :
    l∈Test k R Λ I ↔ @Continuous _ _ (adicBasis I Λ).topology ⊥ l := by
  rw [module_topology k R Λ I]
  exact ChartTest.probe_iff _ _

def display [IsAdicComplete I Λ] :
    Display (moduleMk k R Λ I) (moduleView k R Λ I) :=
  ⟨fun _ _ => rfl,fun n => map_add (moduleMk k R Λ I n),
    fun n => map_smul (moduleMk k R Λ I n)⟩

variable [IsNoetherianRing R] [Module.Finite R Λ] [FiniteDimensional k (R ⧸ I)]

theorem tests : Tests (moduleMk k R Λ I) (evaluate k R Λ I) := by
  letI : ∀ n, FiniteDimensional k (RingQuot R I n) := finite_ring_jets I
  letI : ∀ n, FiniteDimensional k (ModuleQuot R Λ I n) :=
    fun n => finite_dimensional_module_quotient k R Λ I n
  exact ChartTest.tests (moduleChart k R Λ I)

variable [IsAdicComplete I Λ]

def chart : Λ ≃ₗ[k] Dual k (Test k R Λ I) :=
  (display k R Λ I).iso (tests k R Λ I)

theorem chart_eq (a : Λ) : chart k R Λ I a = evaluate k R Λ I a :=
  (display k R Λ I).iso_put (tests k R Λ I) a

theorem chart_apply (a : Λ) (t : Test k R Λ I) : chart k R Λ I a t = t.val a := by
  rw [chart_eq];rfl

theorem continuous :
    @Continuous _ _ (adicBasis I Λ).topology (weak k (Test k R Λ I)) (chart k R Λ I) := by
  rw [← moduleView_top k R Λ I]
  exact (display k R Λ I).continuous (tests k R Λ I)

theorem inverse :
    @Continuous _ _ (weak k (Test k R Λ I)) (adicBasis I Λ).topology (chart k R Λ I).symm := by
  rw [← moduleView_top k R Λ I]
  exact (display k R Λ I).inverse (tests k R Λ I)

#print axioms chart_apply
#print axioms continuous
#print axioms inverse
end Canonical
end HigherReconstruction.PCDual.Joint
