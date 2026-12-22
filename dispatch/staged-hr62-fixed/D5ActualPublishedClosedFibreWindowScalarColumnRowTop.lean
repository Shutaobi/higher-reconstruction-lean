import D5ActualPublishedClosedFibreWindowScalarColumnRow
import D5ActualPublishedClosedFibreWindowFreeRingCoordinates

/-! The native scalar column and row read their actual coefficient
vector and functional on the top of the same fibre window. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1) (I : Finset (Option (Fin 5))) (n : ℕ)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ (nativeStructureModule Xκ)
local notation "Oκ" => nativeStructureModule Xκ
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "eκ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
local notation "vκ" => nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I n
local notation "colκ" => nativeD5OriginalKappaWindowScalarColumn K c i hi I n
local notation "rowκ" => nativeD5OriginalKappaWindowScalarRow K c i hi I n

theorem nativeD5OriginalKappaWindowScalarColumn_top (v : Fin n → Bκ) (x : chartSections Wκ Cκ) :
    vκ ((colκ v).val.app (op Wκ) x) = eκ x • v := by
  funext j
  let π : Pκ ⟶ Cκ := Limits.Pi.π Fκ j
  let σ : Bκ →+* End Cκ := nativeActualMeetEndOpenScalarRingHom Wκ Oκ
  have hπ : π.val.app (op Wκ) ((colκ v).val.app (op Wκ) x) = (σ (v j)).val.app (op Wκ) x :=
    congrArg (fun f : Cκ ⟶ Cκ => f.val.app (op Wκ) x)
      (nativeD5OriginalKappaWindowScalarColumn_reads K c i hi I n v j)
  change vκ ((colκ v).val.app (op Wκ) x) j = eκ x * v j
  calc
    _ = eκ (π.val.app (op Wκ) ((colκ v).val.app (op Wκ) x)) :=
      nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I n ((colκ v).val.app (op Wκ) x) j
    _ = eκ ((σ (v j)).val.app (op Wκ) x) := congrArg eκ hπ
    _ = v j * eκ x := nativeD5OriginalKappaWindowStructureScalar_inside K c i hi I (v j) x
    _ = _ := mul_comm _ _

theorem nativeD5OriginalKappaWindowScalarRow_top (v : Fin n → Bκ) (x : chartSections Wκ Pκ) :
    eκ ((rowκ v).val.app (op Wκ) x) = ∑ k : Fin n, v k * vκ x k := by
  let π (k : Fin n) : Pκ ⟶ Cκ := Limits.Pi.π Fκ k
  let σ : Bκ →+* End Cκ := nativeActualMeetEndOpenScalarRingHom Wκ Oκ
  let ev : (Pκ ⟶ Cκ) →+ (chartSections Wκ Pκ →ₗ[Bκ] chartSections Wκ Cκ) :=
    { toFun := fun f => (f.val.app (op Wκ)).hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsum : ev (rowκ v) x = ∑ k : Fin n, ev (π k ≫ σ (v k)) x := by
    change ev (∑ k : Fin n, π k ≫ σ (v k)) x = _
    rw [map_sum, LinearMap.sum_apply]
  change eκ (ev (rowκ v) x) = _
  calc
    _ = eκ (∑ k : Fin n, ev (π k ≫ σ (v k)) x) := congrArg eκ hsum
    _ = ∑ k : Fin n, eκ (ev (π k ≫ σ (v k)) x) := map_sum eκ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      let y : chartSections Wκ Cκ := (π k).val.app (op Wκ) x
      exact (nativeD5OriginalKappaWindowStructureScalar_inside K c i hi I (v k) y).trans
        (congrArg (fun a : Bκ => v k * a)
          (nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I n x k).symm)

#print axioms nativeD5OriginalKappaWindowScalarColumn_top
#print axioms nativeD5OriginalKappaWindowScalarRow_top
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
