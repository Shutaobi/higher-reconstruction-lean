import D5ActualPublishedCompletedMarkedComplementScalars
import D5ActualOriginalCompletedAffineMomentRead

/-! The actual section kernel, with the actual completed target scalar
action, reads every signed affine Cartan parameter (including extending)
by the same original degree-zero scalar. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)
local notation "R₀" => Local.BaseRing c
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

theorem nativeD5PublishedCompletedComplement_signed_moment
    (v : Option (Fin 5)) (x : M₀) :
    letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
    originalCompletedAffineMomentScalar K c i hi (actualCBHTraceClass K (MvPolynomial.X v)) • x =
      morphism c (affineArcFromDisk c (actualD5AffineMoment (diskArc c) v)) • x := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  exact congrArg (fun a : R₀ => a • x) (originalCompletedAffineMomentScalar_reads K c i hi v)

#print axioms nativeD5PublishedCompletedComplement_signed_moment
end HigherReconstruction.D5ActualAffine
end
