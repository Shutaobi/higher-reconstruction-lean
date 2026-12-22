import D5ActualPublishedClosedFibreWindowStructureTensorFace

/-! The original split maps on the nonreduced fibre, now with their
scalar endpoint the actual Γ of the fibre window rather than its
tensor presentation. Both squares use the original restriction β. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J)
variable (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "βχ" => nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
local notation "eχ" => nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi
local notation "jχ" => nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D
local notation "pχ" => nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D
local notation "rχ" => nativeD5OriginalKappaOldUWindowTensorRestrict K h c i hi U

theorem nativeD5OriginalKappaFibreMarkedUnit_onStructureSections_face :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    ∀ b : Bχ I, rχ (jχ I ((eχ I).symm b)) =
      jχ J ((eχ J).symm (βχ b)) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let g := nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi
  let eI := eχ I
  let eJ := eχ J
  intro b
  have hscalar : g (eI.symm b) = eJ.symm (βχ b) := by
    apply eJ.injective
    calc
      eJ (g (eI.symm b)) = βχ (eI (eI.symm b)) :=
        nativeD5OriginalKappaFibreWindowStructureTensorEquiv_face h c i hi (eI.symm b)
      _ = βχ b := congrArg βχ (eI.apply_symm_apply b)
      _ = eJ (eJ.symm (βχ b)) := (eJ.apply_symm_apply (βχ b)).symm
  exact (nativeD5OriginalKappaOldUMarkedTensorUnit_face h c i hi D (eI.symm b)).trans
    (congrArg (jχ J) hscalar)

theorem nativeD5OriginalKappaFibreMarkedProjection_onStructureSections_face :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    ∀ z : Bχ I ⊗[Aχ I] Mχ I, eχ J (pχ J (rχ z)) = βχ (eχ I (pχ I z)) := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  intro z
  calc
    _ = eχ J (nativeD5OriginalKappaFibreWindowStructureTensorRestrict h c i hi (pχ I z)) :=
      congrArg (eχ J) (nativeD5OriginalKappaOldUMarkedTensorProjection_face h c i hi D z).symm
    _ = _ := nativeD5OriginalKappaFibreWindowStructureTensorEquiv_face h c i hi (pχ I z)

theorem nativeD5OriginalKappaFibreMarked_onStructureSections_split :
    letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
    ∀ b : Bχ I, eχ I (pχ I (jχ I ((eχ I).symm b))) = b := by
  letI : Algebra (Aχ I) (Bχ I) := nativeD5OriginalKappaWindowAlgebra K c i hi I
  intro b
  have hsplit : pχ I (jχ I ((eχ I).symm b)) = (eχ I).symm b :=
    DFunLike.congr_fun (nativeD5OriginalKappaOldUMarkedTensor_split c i hi D I) ((eχ I).symm b)
  exact (congrArg (eχ I) hsplit).trans ((eχ I).apply_symm_apply b)

#print axioms nativeD5OriginalKappaFibreMarkedUnit_onStructureSections_face
#print axioms nativeD5OriginalKappaFibreMarkedProjection_onStructureSections_face
#print axioms nativeD5OriginalKappaFibreMarked_onStructureSections_split
end HigherReconstruction.D5ActualAffine
end
