import D5ActualMarkedGlobalFixedColumnEquiv
import D5ActualMarkedModuleSummandEqualizer
import D5ActualPublishedSameBundleCentralEndSpecialization

/-! Central section modules of the actual restricted bundle, selected by
the reductions of the original completed marks. In the actual cut from
D5ActualPublishedSameBundleCentralEndSpecialization these are the
labelled-sections inputs of the manuscript's OnColumns test. The only
remaining free-mark premise is the equality for the original split,
not a choice of a replacement central family. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}

abbrev NativeD5PublishedActualCentralMarkedTimeCut
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules) :=
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  Time.MarkedSpecialization (Γ := End T) (Δ := End T') (timeMap c)

variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

def nativeD5PublishedCentralReducedMarkedSummand
    (e : End T) (he : e * e = e) :
    let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    let β := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
    NativeActualMarkedModuleSummand T' (cut.red e) := by
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  refine NativeActualMarkedModuleSummand.ofActualIdempotent (cut.red e) ?_
  change cut.red e * cut.red e = cut.red e
  rw [← map_mul, he]

def nativeD5PublishedCentralReducedMarkedColumnEquiv
    (e e₀ : End T) (he : e * e = e)
    (j : nativeStructureModule (publishedCompletedCentralSurface K c i hi) ⟶ T')
    (p : T' ⟶ nativeStructureModule (publishedCompletedCentralSurface K c i hi))
    (split : j ≫ p = 𝟙 _)
    (readFree :
      let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
      let β := nativeD5PublishedCentralGamma K c i hi
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
      letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
      cut.red e₀ = End.of (p ≫ j)) :
    let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    let β := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
    let P := nativeD5PublishedCentralReducedMarkedSummand K c i hi cut e he
    letI : Module (centralRing K) (NativeActualGlobalSections P.summand) :=
      nativeActualGlobalSectionBaseModule β P.summand
    Time.fixed (R := centralRing K) (cut.red e) (cut.red e₀) ≃ₗ[centralRing K]
      NativeActualGlobalSections P.summand := by
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  let P := nativeD5PublishedCentralReducedMarkedSummand K c i hi cut e he
  letI : Module (centralRing K) (NativeActualGlobalSections P.summand) :=
    nativeActualGlobalSectionBaseModule β P.summand
  change Time.fixed (R := centralRing K) (cut.red e) (cut.red e₀) ≃ₗ[centralRing K]
    NativeActualGlobalSections P.summand
  have h : cut.red e₀ = End.of (p ≫ j) := readFree
  rw [h]
  exact nativeActualMarkedGlobalFixedColumnEquiv β j p split P

#print axioms nativeD5PublishedCentralReducedMarkedSummand
#print axioms nativeD5PublishedCentralReducedMarkedColumnEquiv
end HigherReconstruction.D5ActualAffine
end
