import D5ActualPublishedClosedFibreOldWindowScalar
import D5ActualAtlasEval
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.Finite

/-! The exact affine scalar extension of the original old U along
the scheme-theoretic origin fibre. The source sections are those of
the literal old finite window, with its actual map rho into the
structure sections on the corresponding published nonreduced face.
This is local tensor data, not a global pullback sheaf or an H¹ theorem. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
noncomputable section

namespace HigherReconstruction.D5ActualAffine

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev NativeD5OriginalKappaOldWindowRing (I : Finset (Option (Fin 5))) : Type u :=
  Γ(independentOldRawScheme K, actualOldKappaFiniteWindow K I)

abbrev NativeD5OriginalKappaOldWindowUSections
    (U : (independentOldRawScheme K).Modules) (I : Finset (Option (Fin 5))) : Type u :=
  chartSections (actualOldKappaFiniteWindow K I) U

variable (c i : K) (hi : i ^ 2 = -1)

abbrev NativeD5OriginalKappaFibreWindowRing (I : Finset (Option (Fin 5))) : Type u :=
  Γ(publishedCompletedFieldFibre K c i hi (residue c), publishedClosedFibreFiniteOpen K c i hi I)

def nativeD5OriginalKappaWindowAlgebra (I : Finset (Option (Fin 5))) :
    Algebra (NativeD5OriginalKappaOldWindowRing K I) (NativeD5OriginalKappaFibreWindowRing K c i hi I) :=
  (actualKappaOriginalOldWindowScalar K c i hi I).hom.toAlgebra

def nativeD5OriginalKappaOldUWindowTensorUnit (U : (independentOldRawScheme K).Modules)
    (I : Finset (Option (Fin 5))) :
    let A := NativeD5OriginalKappaOldWindowRing K I
    let B := NativeD5OriginalKappaFibreWindowRing K c i hi I
    let M := NativeD5OriginalKappaOldWindowUSections K U I
    letI : Algebra A B := nativeD5OriginalKappaWindowAlgebra K c i hi I
    M →ₗ[A] B ⊗[A] M :=
  letI := nativeD5OriginalKappaWindowAlgebra K c i hi I
  TensorProduct.mk (NativeD5OriginalKappaOldWindowRing K I) (NativeD5OriginalKappaFibreWindowRing K c i hi I)
    (NativeD5OriginalKappaOldWindowUSections K U I) 1

theorem nativeD5OriginalKappaOldUWindowTensor_isBaseChange (U : (independentOldRawScheme K).Modules)
    (I : Finset (Option (Fin 5))) :
    let B := NativeD5OriginalKappaFibreWindowRing K c i hi I
    letI := nativeD5OriginalKappaWindowAlgebra K c i hi I
    IsBaseChange B (nativeD5OriginalKappaOldUWindowTensorUnit K c i hi U I) :=
  letI := nativeD5OriginalKappaWindowAlgebra K c i hi I
  TensorProduct.isBaseChange (R := NativeD5OriginalKappaOldWindowRing K I)
    (M := NativeD5OriginalKappaOldWindowUSections K U I) (S := NativeD5OriginalKappaFibreWindowRing K c i hi I)

theorem nativeD5OriginalKappaOldUWindowTensor_finiteProjective
    (U : (independentOldRawScheme K).Modules) (I : Finset (Option (Fin 5)))
    (hfin : Module.Finite (NativeD5OriginalKappaOldWindowRing K I) (NativeD5OriginalKappaOldWindowUSections K U I))
    (hproj : Module.Projective (NativeD5OriginalKappaOldWindowRing K I) (NativeD5OriginalKappaOldWindowUSections K U I)) :
    let A := NativeD5OriginalKappaOldWindowRing K I
    let B := NativeD5OriginalKappaFibreWindowRing K c i hi I
    let M := NativeD5OriginalKappaOldWindowUSections K U I
    letI : Algebra A B := nativeD5OriginalKappaWindowAlgebra K c i hi I
    Module.Finite B (B ⊗[A] M) ∧ Module.Projective B (B ⊗[A] M) := by
  letI := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI := hfin
  letI := hproj
  exact ⟨inferInstance, inferInstance⟩

#print axioms nativeD5OriginalKappaOldUWindowTensorUnit
#print axioms nativeD5OriginalKappaOldUWindowTensor_isBaseChange
#print axioms nativeD5OriginalKappaOldUWindowTensor_finiteProjective

end HigherReconstruction.D5ActualAffine
end
