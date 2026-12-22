import D5ActualPublishedClosedFibreWindowFreeRingCoordinates

/-! The specified sheaf matrix acts on the literal free coordinates
on its own fibre window by ordinary matrix multiplication. This
uses its verified categorical rows and the actual O(W) action. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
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
local notation "eκ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
local notation "zκ" => nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I n
local notation "φκ" => nativeD5OriginalKappaWindowMatrixEnd K c i hi I n

theorem nativeD5OriginalKappaWindowMatrixEnd_ringCoordinate
    (A : Fin n → Fin n → Bκ) (x : chartSections Wκ Pκ) (j : Fin n) :
    zκ ((φκ A).val.app (op Wκ) x) j = ∑ k : Fin n, A j k * zκ x k := by
  let π (k : Fin n) : Pκ ⟶ Cκ := Limits.Pi.π Fκ k
  let σ : Bκ →+* End Cκ := nativeActualMeetEndOpenScalarRingHom Wκ Oκ
  let ev : (Pκ ⟶ Cκ) →+ (chartSections Wκ Pκ →ₗ[Bκ] chartSections Wκ Cκ) :=
    { toFun := fun f => (f.val.app (op Wκ)).hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have row : φκ A ≫ π j = ∑ k : Fin n, π k ≫ σ (A j k) :=
    nativeD5OriginalKappaWindowMatrixEnd_reads K c i hi I n A j
  have hrow : ev (φκ A ≫ π j) x = ∑ k : Fin n, ev (π k ≫ σ (A j k)) x := by
    calc
      _ = ev (∑ k : Fin n, π k ≫ σ (A j k)) x := congrArg (fun f => ev f x) row
      _ = _ := by rw [map_sum, LinearMap.sum_apply]
  calc
    _ = eκ (ev (φκ A ≫ π j) x) :=
      nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I n ((φκ A).val.app (op Wκ) x) j
    _ = eκ (∑ k : Fin n, ev (π k ≫ σ (A j k)) x) := congrArg eκ hrow
    _ = ∑ k : Fin n, eκ (ev (π k ≫ σ (A j k)) x) := map_sum eκ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      let y : chartSections Wκ Cκ := (π k).val.app (op Wκ) x
      have scalar :
          eκ ((σ (A j k)).val.app (op Wκ) y) = A j k * eκ y :=
        nativeD5OriginalKappaWindowStructureScalar_inside K c i hi I (A j k) y
      exact scalar.trans (congrArg (fun a : Bκ => A j k * a)
        (nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I n x k).symm)

#print axioms nativeD5OriginalKappaWindowMatrixEnd_ringCoordinate
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
