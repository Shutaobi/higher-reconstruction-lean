import D5ActualPublishedClosedFibreSameOldUMarkedSections

/-! Extend the same old j,p along the actual \(\rho_I\). On the source
structure module the resulting section ring factor is B ⊗[A] A;
the two maps are tensorings of the old sheaf components. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable {K : Type u} [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)
variable (I : Finset (Option (Fin 5)))

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K I
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U I

def nativeD5OriginalKappaOldUMarkedTensorUnit :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    (Bχ ⊗[Aχ] Aχ) →ₗ[Bχ] (Bχ ⊗[Aχ] Mχ) := by
  letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
  exact (nativeD5OriginalKappaOldUMarkedSectionsUnit D I).baseChange Bχ

def nativeD5OriginalKappaOldUMarkedTensorProjection :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    (Bχ ⊗[Aχ] Mχ) →ₗ[Bχ] (Bχ ⊗[Aχ] Aχ) := by
  letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
  exact (nativeD5OriginalKappaOldUMarkedSectionsProjection D I).baseChange Bχ

theorem nativeD5OriginalKappaOldUMarkedTensorUnit_tmul (b : Bχ) (a : Aχ) :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D I (b ⊗ₜ[Aχ] a) =
      b ⊗ₜ[Aχ] nativeD5OriginalKappaOldUMarkedSectionsUnit D I a := rfl

theorem nativeD5OriginalKappaOldUMarkedTensorProjection_tmul (b : Bχ) (x : Mχ) :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D I (b ⊗ₜ[Aχ] x) =
      b ⊗ₜ[Aχ] nativeD5OriginalKappaOldUMarkedSectionsProjection D I x := rfl

theorem nativeD5OriginalKappaOldUMarkedTensor_split :
    letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
    (nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D I).comp
      (nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D I) = LinearMap.id := by
  letI : Algebra Aχ Bχ := nativeD5OriginalKappaWindowAlgebra K c i hi I
  apply TensorProduct.AlgebraTensorModule.ext
  intro b a
  have h : nativeD5OriginalKappaOldUMarkedSectionsProjection D I
      (nativeD5OriginalKappaOldUMarkedSectionsUnit D I a) = a :=
    DFunLike.congr_fun (nativeD5OriginalKappaOldUMarkedSections_split D I) a
  calc
    _ = nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D I
        (b ⊗ₜ[Aχ] nativeD5OriginalKappaOldUMarkedSectionsUnit D I a) :=
      congrArg (nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D I)
        (nativeD5OriginalKappaOldUMarkedTensorUnit_tmul c i hi D I b a)
    _ = b ⊗ₜ[Aχ] nativeD5OriginalKappaOldUMarkedSectionsProjection D I
          (nativeD5OriginalKappaOldUMarkedSectionsUnit D I a) :=
      nativeD5OriginalKappaOldUMarkedTensorProjection_tmul c i hi D I b _
    _ = _ := congrArg (fun z : Aχ => b ⊗ₜ[Aχ] z) h

#print axioms nativeD5OriginalKappaOldUMarkedTensorUnit_tmul
#print axioms nativeD5OriginalKappaOldUMarkedTensorProjection_tmul
#print axioms nativeD5OriginalKappaOldUMarkedTensor_split
end HigherReconstruction.D5ActualAffine
end
