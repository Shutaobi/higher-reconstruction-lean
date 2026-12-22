import D5ActualOriginalCompletedTimeRegular
import D5ActualOriginalCompletedChartCentralCut
import HROriginalKMOriginalWireArcScalarSquare

/-! On the actual entire t=0 central surface ring, the ORIGINAL
five Cartan parameters all read zero. Use the same marked arc,
literal map to the completion, and actual time quotient, not the
maximal-residue-field fiber nor a newly chosen zero-base map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalWireArcScalarSquare HROriginalKMArcManuscriptCoordinates
open Moment.Transfer.GeometryMap.Reduction
universe u
variable {K : Type u} [Field K]

theorem markedOriginalDiskRoots_vanish_of_time_zero
    {F : Type u} [CommRing F] (f : Base K →+* F)
    (ht : f (PowerSeries.X : Base K) = 0) (c : K) (j : Fin 5) :
    f (diskArc c j) = 0 := by
  have single (a b d e z : ℤ) : f (rootCore PowerSeries.C PowerSeries.X c a b d e z) = 0 := by
    rw [map_rootCore, ht]
    simp only [rootCore, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  fin_cases j <;> exact single _ _ _ _ _

variable [CharZero K]

def originalDiskToWholeCentral (c : K) : Base K →+* centralRing K :=
  (timeMap c).q.comp ((morphism c).comp (affineArcFromDisk c))

theorem originalDiskToWholeCentral_time (c : K) :
    originalDiskToWholeCentral c (PowerSeries.X : Base K) = 0 := by
  change (timeMap c).q (morphism c (affineArcFromDisk c (PowerSeries.X : Base K))) = 0
  have h : morphism c (affineArcFromDisk c (PowerSeries.X : Base K)) = Local.time c :=
    actualOriginalCompletedTime_reads_disk c
  rw [h]
  exact ((timeMap c).ker (Local.time c)).mpr ⟨1, by change Local.time c * 1 = Local.time c; rw [mul_one]⟩

def originalWireToWholeCentral (c i : K) (hi : i ^ 2 = -1) :
    HROriginalWireBase.Surface K →+* centralRing K :=
  (timeMap c).q.comp ((morphism c).comp (wireToAffineArc c i hi))

theorem originalWireToWholeCentral_reads_b (c i : K) (hi : i ^ 2 = -1) (j : Fin 5) :
    originalWireToWholeCentral c i hi (originalBToSurface K (MvPolynomial.X j)) = 0 := by
  let F := (timeMap c).q.comp (morphism c)
  change F (wireToAffineArc c i hi (originalBToSurface K (MvPolynomial.X j))) = 0
  have read : wireToAffineArc c i hi (originalBToSurface K (MvPolynomial.X j)) =
      affineArcFromDisk c (parameter c (MvPolynomial.X j)) :=
    DFunLike.congr_fun (wireToAffineArc_reads_parameter c i hi) (MvPolynomial.X j)
  rw [read, parameter_X]
  exact markedOriginalDiskRoots_vanish_of_time_zero (originalDiskToWholeCentral c) (originalDiskToWholeCentral_time c) c j

def originalCartanOrigin (K : Type u) [Field K] : OriginalParameters K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun _ : Fin 5 => 0)

def originalWholeCentralConstant (c i : K) (hi : i ^ 2 = -1) : K →+* centralRing K :=
  ((originalWireToWholeCentral c i hi).comp (originalBToSurface K)).comp MvPolynomial.C

theorem originalWireToWholeCentral_factors_originalCartanOrigin (c i : K) (hi : i ^ 2 = -1) :
    (originalWireToWholeCentral c i hi).comp (originalBToSurface K) =
      (originalWholeCentralConstant c i hi).comp (originalCartanOrigin K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    simp only [RingHom.comp_apply, originalCartanOrigin, originalWholeCentralConstant,
      MvPolynomial.eval₂Hom_C, RingHom.id_apply]
  · intro j
    simp only [RingHom.comp_apply, originalCartanOrigin, MvPolynomial.eval₂Hom_X',
      map_zero, originalWireToWholeCentral_reads_b]

#print axioms markedOriginalDiskRoots_vanish_of_time_zero
#print axioms originalDiskToWholeCentral_time
#print axioms originalWireToWholeCentral_reads_b
#print axioms originalWireToWholeCentral_factors_originalCartanOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
