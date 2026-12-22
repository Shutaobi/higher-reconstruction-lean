import D5ActualPublishedClosedFibreWindowFreeSectionsEquiv
import D5ActualMeetSectionsInsideOriginalFace

/-! At its own actual fibre window, the native free meet structure
module evaluates to the literal finite list of structure sections.
The scalar operators used in the matrix construction become ordinary
multiplication in precisely that ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5))) (n : ℕ)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n

def nativeD5OriginalKappaWindowStructureInsideEquiv :
    chartSections Wκ Cκ ≃ₗ[Bκ] Bκ :=
  (nativeActualMeetSectionsInsideEquiv Wκ Wκ le_rfl Oκ).symm

theorem nativeD5OriginalKappaWindowStructureScalar_inside
    (a : Bκ) (z : chartSections Wκ Cκ) :
    nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
        ((nativeActualMeetEndOpenScalarRingHom Wκ Oκ a).val.app (op Wκ) z) =
      a * nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I z := by
  let e := nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
  have he : (nativeActualMeetEndOpenScalarRingHom Wκ Oκ a).val.app (op Wκ) z = a • z :=
    nativeActualMeetEndOpenScalar_eval Wκ Wκ Oκ a z
  exact (congrArg e he).trans (e.map_smul a z)

def nativeD5OriginalKappaWindowFreeRingCoordinates :
    chartSections Wκ Pκ ≃ₗ[Bκ] (Fin n → Bκ) := by
  let q : chartSections Wκ Pκ ≃ₗ[Bκ] (Fin n → chartSections Wκ Cκ) :=
    nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n Wκ
  let e : chartSections Wκ Cκ ≃ₗ[Bκ] Bκ :=
    nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
  refine
    { toFun := fun x j => e (q x j)
      invFun := fun v => q.symm (fun j => e.symm (v j))
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    funext j
    change e (q (x + y) j) = e (q x j) + e (q y j)
    exact (congrArg (fun z : Fin n → chartSections Wκ Cκ => e (z j)) (q.map_add x y)).trans
      (e.map_add (q x j) (q y j))
  · intro a x
    funext j
    change e (q (a • x) j) = a • e (q x j)
    exact (congrArg (fun z : Fin n → chartSections Wκ Cκ => e (z j)) (q.map_smul a x)).trans
      (e.map_smul a (q x j))
  · intro x
    have h : (fun j : Fin n => e.symm (e (q x j))) = q x :=
      funext fun j => e.symm_apply_apply (q x j)
    exact (congrArg q.symm h).trans (q.symm_apply_apply x)
  · intro v
    funext j
    change e (q (q.symm (fun k : Fin n => e.symm (v k))) j) = v j
    exact (congrArg (fun z : Fin n → chartSections Wκ Cκ => e (z j))
      (q.apply_symm_apply (fun k => e.symm (v k)))).trans (e.apply_symm_apply (v j))

theorem nativeD5OriginalKappaWindowFreeRingCoordinates_reads
    (x : chartSections Wκ Pκ) (j : Fin n) :
    nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I n x j =
      nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
        ((Limits.Pi.π Fκ j).val.app (op Wκ) x) := by
  let e : chartSections Wκ Cκ ≃ₗ[Bκ] Bκ :=
    nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
  let ev : chartSections Wκ Pκ →ₗ[Bκ] chartSections Wκ Cκ :=
    ((Limits.Pi.π Fκ j).val.app (op Wκ)).hom
  change e (nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n Wκ x j) = e (ev x)
  exact congrArg e (nativeD5OriginalKappaWindowFreeSectionsEquiv_reads K c i hi I n Wκ x j)

#print axioms nativeD5OriginalKappaWindowStructureScalar_inside
#print axioms nativeD5OriginalKappaWindowFreeRingCoordinates
#print axioms nativeD5OriginalKappaWindowFreeRingCoordinates_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
