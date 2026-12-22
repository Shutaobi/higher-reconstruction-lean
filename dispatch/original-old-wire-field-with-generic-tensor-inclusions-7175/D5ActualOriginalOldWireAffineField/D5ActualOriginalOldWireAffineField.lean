import HROriginalKMOriginalCartanBase
import D5ActualFibreTensorPolynomialSurj
import Mathlib.Algebra.Category.Ring.Constructions

/-! The actual field base change of an original pre-arc affine chart
arrow to the old Wire. Both arrows in the pushout are literal; no
arc, completion, or altered scalar target occurs. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldWireFieldFibre
open HROriginalWireBase HigherReconstruction.D5ActualAffine
universe u
variable {K E F : Type u} [Field K] [CommRing E] [Field F]
variable (q : Surface K →+* E) (rho : Surface K →+* F)

abbrev OriginalOldWireAffineField : Type u :=
  letI : Algebra (Surface K) F := rho.toAlgebra
  letI : Algebra (Surface K) E := q.toAlgebra
  F ⊗[Surface K] E

instance originalOldWireAffineField_commRing : CommRing (OriginalOldWireAffineField q rho) := by
  letI : Algebra (Surface K) F := rho.toAlgebra
  letI : Algebra (Surface K) E := q.toAlgebra
  exact inferInstanceAs (CommRing (F ⊗[Surface K] E))

def originalOldWireAffineField_scalar : F →+* OriginalOldWireAffineField q rho := by
  letI : Algebra (Surface K) F := rho.toAlgebra
  letI : Algebra (Surface K) E := q.toAlgebra
  exact (actualFibreTensorLeft (S := Surface K) (F := F) (A := E)).toRingHom

def originalOldWireAffineField_source : E →+* OriginalOldWireAffineField q rho := by
  letI : Algebra (Surface K) F := rho.toAlgebra
  letI : Algebra (Surface K) E := q.toAlgebra
  exact (actualFibreTensorRight (S := Surface K) (F := F) (A := E)).toRingHom

theorem originalOldWireAffineField_isPushout :
    IsPushout (CommRingCat.ofHom rho) (CommRingCat.ofHom q)
      (CommRingCat.ofHom (originalOldWireAffineField_scalar q rho))
      (CommRingCat.ofHom (originalOldWireAffineField_source q rho)) := by
  letI : Algebra (Surface K) F := rho.toAlgebra
  letI : Algebra (Surface K) E := q.toAlgebra
  exact IsPushout.of_isColimit (CommRingCat.pushoutCoconeIsColimit (Surface K) F E)

theorem originalOldWireAffineField_reads_wire (a : Surface K) :
    originalOldWireAffineField_source q rho (q a) =
      originalOldWireAffineField_scalar q rho (rho a) := by
  letI : Algebra (Surface K) F := rho.toAlgebra
  letI : Algebra (Surface K) E := q.toAlgebra
  let l : F →ₐ[Surface K] F ⊗[Surface K] E := actualFibreTensorLeft
  let r : E →ₐ[Surface K] F ⊗[Surface K] E := actualFibreTensorRight
  change r (algebraMap (Surface K) E a) = l (algebraMap (Surface K) F a)
  exact (r.commutes a).trans (l.commutes a).symm

#print axioms originalOldWireAffineField_isPushout
#print axioms originalOldWireAffineField_reads_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldWireFieldFibre
end
