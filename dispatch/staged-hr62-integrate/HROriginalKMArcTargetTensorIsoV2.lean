import HROriginalKMOriginalArcChartFunctorLaws

/-! At the original contraction target (q = id), the proven Cartan
tensor is the manuscript affine arc target itself, with exact wire and
disk generators.  This identifies the base ring, not any unrelated
isomorphic affine contraction. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcTargetTensorIso

open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare HROriginalKMOriginalWireArcUniversalLift HROriginalKMOriginalWireArcRingPushout
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcTensorPushouts HROriginalKMOriginalArcChartFunctorLaws
universe u
variable {K : Type u} [Field K]
variable (c i : K) (hi : i ^ 2 = -1)

local notation "Q" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "q₀" => RingHom.id Q
local notation "T" => firstArcTensor c q₀

def firstTargetTensorToActual : T →+* Surface c :=
  ((originalChart_arc_ring_pushout c q₀).desc
    (CommRingCat.ofHom (affineArcFromDisk c))
    (CommRingCat.ofHom (wireToAffineArc c i hi)) (wireArcRing_square c i hi).symm).hom

theorem firstTargetTensorToActual_on_disk :
    (firstTargetTensorToActual c i hi).comp (diskToFirstArcTensor c q₀) = affineArcFromDisk c :=
  congrArg (fun v => v.hom) ((originalChart_arc_ring_pushout c q₀).inl_desc
    (CommRingCat.ofHom (affineArcFromDisk c))
    (CommRingCat.ofHom (wireToAffineArc c i hi)) (wireArcRing_square c i hi).symm)

theorem firstTargetTensorToActual_on_wire :
    (firstTargetTensorToActual c i hi).comp (chartToFirstArcTensor c q₀) = wireToAffineArc c i hi :=
  congrArg (fun v => v.hom) ((originalChart_arc_ring_pushout c q₀).inr_desc
    (CommRingCat.ofHom (affineArcFromDisk c))
    (CommRingCat.ofHom (wireToAffineArc c i hi)) (wireArcRing_square c i hi).symm)

private theorem firstTarget_actual_inverse :
    (firstTargetTensorToActual c i hi).comp (affineTargetToFirstArc c q₀ i hi) = RingHom.id _ := by
  apply wireArcLift_unique c i hi
  · apply RingHom.ext
    intro b
    calc
      firstTargetTensorToActual c i hi (affineTargetToFirstArc c q₀ i hi (affineArcFromDisk c b)) =
          firstTargetTensorToActual c i hi (diskToFirstArcTensor c q₀ b) :=
        congrArg (firstTargetTensorToActual c i hi)
          (DFunLike.congr_fun (affineTargetToFirstArc_reads_disk c q₀ i hi) b)
      _ = affineArcFromDisk c b := DFunLike.congr_fun (firstTargetTensorToActual_on_disk c i hi) b
  · apply RingHom.ext
    intro x
    calc
      firstTargetTensorToActual c i hi (affineTargetToFirstArc c q₀ i hi (wireToAffineArc c i hi x)) =
          firstTargetTensorToActual c i hi (chartToFirstArcTensor c q₀ x) :=
        congrArg (firstTargetTensorToActual c i hi)
          (DFunLike.congr_fun (affineTargetToFirstArc_reads_wire c q₀ i hi) x)
      _ = wireToAffineArc c i hi x := DFunLike.congr_fun (firstTargetTensorToActual_on_wire c i hi) x

private theorem firstTarget_tensor_inverse :
    (affineTargetToFirstArc c q₀ i hi).comp (firstTargetTensorToActual c i hi) = RingHom.id T := by
  apply firstArcMap_hom_ext c q₀
  · apply RingHom.ext
    intro b
    calc
      affineTargetToFirstArc c q₀ i hi (firstTargetTensorToActual c i hi (diskToFirstArcTensor c q₀ b)) =
          affineTargetToFirstArc c q₀ i hi (affineArcFromDisk c b) :=
        congrArg (affineTargetToFirstArc c q₀ i hi) (DFunLike.congr_fun (firstTargetTensorToActual_on_disk c i hi) b)
      _ = diskToFirstArcTensor c q₀ b := DFunLike.congr_fun (affineTargetToFirstArc_reads_disk c q₀ i hi) b
  · apply RingHom.ext
    intro x
    calc
      affineTargetToFirstArc c q₀ i hi (firstTargetTensorToActual c i hi (chartToFirstArcTensor c q₀ x)) =
          affineTargetToFirstArc c q₀ i hi (wireToAffineArc c i hi x) :=
        congrArg (affineTargetToFirstArc c q₀ i hi) (DFunLike.congr_fun (firstTargetTensorToActual_on_wire c i hi) x)
      _ = chartToFirstArcTensor c q₀ x := DFunLike.congr_fun (affineTargetToFirstArc_reads_wire c q₀ i hi) x

def originalArcTargetTensorEquiv : T ≃+* Surface c :=
  RingEquiv.ofRingHom (firstTargetTensorToActual c i hi) (affineTargetToFirstArc c q₀ i hi)
    (firstTarget_actual_inverse c i hi) (firstTarget_tensor_inverse c i hi)

theorem originalArcTargetTensorEquiv_from_disk (b : Base K) :
    originalArcTargetTensorEquiv c i hi (diskToFirstArcTensor c q₀ b) = affineArcFromDisk c b :=
  DFunLike.congr_fun (firstTargetTensorToActual_on_disk c i hi) b

theorem originalArcTargetTensorEquiv_from_wire (x : Q) :
    originalArcTargetTensorEquiv c i hi (chartToFirstArcTensor c q₀ x) = wireToAffineArc c i hi x :=
  DFunLike.congr_fun (firstTargetTensorToActual_on_wire c i hi) x

def originalArcTargetTensorAlgEquiv :
    letI : Algebra (Base K) T := (diskToFirstArcTensor c q₀).toAlgebra
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    T ≃ₐ[Base K] Surface c := by
  letI : Algebra (Base K) T := (diskToFirstArcTensor c q₀).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  exact {
    toRingEquiv := originalArcTargetTensorEquiv c i hi
    commutes' := originalArcTargetTensorEquiv_from_disk c i hi
  }

#print axioms originalArcTargetTensorEquiv
#print axioms originalArcTargetTensorEquiv_from_disk
#print axioms originalArcTargetTensorEquiv_from_wire
#print axioms originalArcTargetTensorAlgEquiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcTargetTensorIso
