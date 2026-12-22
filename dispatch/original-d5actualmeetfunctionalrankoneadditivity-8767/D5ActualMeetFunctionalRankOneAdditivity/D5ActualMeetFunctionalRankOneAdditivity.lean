import D5ActualFunctionalRankOneOnOpen
import D5ActualMeetEndInsideSeparated
import D5ActualMeetInsideEndReadRingHom

/-! Additivity in the vector of the actual rank-one endomorphism.
The proof checks each genuine original section evaluation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetFunctionalRankOne_add (W : X.Opens)
    (p : T ⟶ nativeStructureModule X) (m n : chartSections W T) :
    nativeActualMeetFunctionalRankOne W p (m + n) =
      nativeActualMeetFunctionalRankOne W p m + nativeActualMeetFunctionalRankOne W p n := by
  apply nativeActualMeetEnd_eq_of_insideReads W T
  intro V h
  let read := nativeActualMeetInsideEndReadRingHom W V h T
  letI : Module (chartRing W) (chartSections V T) := nativeActualSectionModule W V h T
  let r : chartSections W T →ₗ[chartRing W] chartSections V T :=
    nativeActualSectionsRestriction W V h T
  let f := nativeActualMeetFunctionalRankOne W p
  have he (y : chartSections W T) : read (f y) = nativeActualFunctionalRankOneAt V p (r y) :=
    nativeActualMeetFunctionalRankOne_insideRead W V h p y
  change read (f (m + n)) = read (f m + f n)
  rw [read.map_add, he (m + n), he m, he n]
  apply LinearMap.ext
  intro x
  change nativeActualFunctionalAt V p x • (r (m + n)) =
    nativeActualFunctionalAt V p x • r m + nativeActualFunctionalAt V p x • r n
  rw [r.map_add, smul_add]

def nativeActualMeetFunctionalRankOneAddHom (W : X.Opens)
    (p : T ⟶ nativeStructureModule X) :
    chartSections W T →+ End (nativeActualMeetCoefficientSheaf W T) :=
  AddMonoidHom.mk' (nativeActualMeetFunctionalRankOne W p) (nativeActualMeetFunctionalRankOne_add W p)

#print axioms nativeActualMeetFunctionalRankOne_add
#print axioms nativeActualMeetFunctionalRankOneAddHom
end HigherReconstruction.D5ActualAffine
end
