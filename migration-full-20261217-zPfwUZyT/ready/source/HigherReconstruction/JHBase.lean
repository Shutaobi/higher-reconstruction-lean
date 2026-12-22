import HigherReconstruction.FKHyp
import HigherReconstruction.PeifferNodeMorse

/-!
# §7.4 literal principal kernel and residual map for the equation read in §3
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] (E : Equation k I R)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
local notation "S₄" => MvPowerSeries I k

def π : S₄ →ₐ[k] R :=
  E.coords.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {E.F}))

theorem marked (x : S₄) :
    E.coords (π E x) = Ideal.Quotient.mk (Ideal.span {E.F}) x :=
  E.coords.apply_symm_apply _

theorem onto : Function.Surjective (π E) := by
  intro x
  obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (E.coords x)
  exact ⟨g,E.coords.injective ((marked E g).trans hg)⟩

theorem kernel : RingHom.ker (π E) = Ideal.span {E.F} := by
  ext x
  rw [RingHom.mem_ker,← map_eq_zero_iff E.coords E.coords.injective,marked,
    Ideal.Quotient.eq_zero_iff_mem]

def ambientAlgebra : Algebra S₄ R := (π E).toRingHom.toAlgebra

theorem tower :
    letI := ambientAlgebra E
    IsScalarTower k S₄ R := by
  letI := ambientAlgebra E
  exact IsScalarTower.of_algebraMap_eq (fun a => ((π E).commutes a).symm)

def hyp :
    letI := ambientAlgebra E
    Hyp S₄ R :=
  Series.presentation (π E) (onto E) E.nz (kernel E)

theorem equation : letI := ambientAlgebra E; (hyp E).w = E.F := rfl

include E in
theorem residue [IsLocalRing R] :
    Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)) :=
  Series.onto_residue (π E) (onto E)

include E in
theorem noetherian [Fintype I] : IsNoetherianRing R :=
  Series.quotient_noetherian (π E) (onto E)

#print axioms π
#print axioms marked
#print axioms onto
#print axioms kernel
#print axioms ambientAlgebra
#print axioms tower
#print axioms hyp
#print axioms equation
#print axioms residue
#print axioms noetherian
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

