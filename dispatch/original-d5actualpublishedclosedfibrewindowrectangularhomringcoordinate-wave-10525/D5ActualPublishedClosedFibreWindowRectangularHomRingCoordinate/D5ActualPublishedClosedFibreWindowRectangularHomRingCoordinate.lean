import D5ActualPublishedClosedFibreWindowRectangularHom
import D5ActualPublishedClosedFibreWindowFreeRingCoordinates

/-! A rectangular sheaf matrix has its literal two-rank coefficient
action in the actual top-window coordinates. This is the evaluated
read used to identify the different-rank kernel transition. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5)))

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Bκ" => NativeD5OriginalKappaFibreWindowRing K c i hi I
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ Oκ
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I
local notation "eκ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi I
local notation "zκ" => nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi I
local notation "Rκ" => nativeD5OriginalKappaWindowRectangularHom K c i hi I

theorem nativeD5OriginalKappaWindowRectangularHom_ringCoordinate {m n : ℕ}
    (A : Fin m → Fin n → Bκ) (x : chartSections Wκ (Pκ n)) (j : Fin m) :
    zκ m ((Rκ A).val.app (op Wκ) x) j = ∑ k : Fin n, A j k * zκ n x k := by
  let π (l : ℕ) (k : Fin l) : Pκ l ⟶ Cκ := Limits.Pi.π (Fκ l) k
  let σ : Bκ →+* End Cκ := nativeActualMeetEndOpenScalarRingHom Wκ Oκ
  let ev : (Pκ n ⟶ Cκ) →+ (chartSections Wκ (Pκ n) →ₗ[Bκ] chartSections Wκ Cκ) :=
    { toFun := fun f => (f.val.app (op Wκ)).hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have row : Rκ A ≫ π m j = ∑ k : Fin n, π n k ≫ σ (A j k) :=
    nativeD5OriginalKappaWindowRectangularHom_reads K c i hi I A j
  have hrow : ev (Rκ A ≫ π m j) x = ∑ k : Fin n, ev (π n k ≫ σ (A j k)) x := by
    calc
      _ = ev (∑ k : Fin n, π n k ≫ σ (A j k)) x := congrArg (fun f => ev f x) row
      _ = _ := by rw [map_sum, LinearMap.sum_apply]
  calc
    _ = eκ (ev (Rκ A ≫ π m j) x) :=
      nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I m
        ((Rκ A).val.app (op Wκ) x) j
    _ = eκ (∑ k : Fin n, ev (π n k ≫ σ (A j k)) x) := congrArg eκ hrow
    _ = ∑ k : Fin n, eκ (ev (π n k ≫ σ (A j k)) x) := map_sum eκ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      let y : chartSections Wκ Cκ := (π n k).val.app (op Wκ) x
      have scalar :
          eκ ((σ (A j k)).val.app (op Wκ) y) = A j k * eκ y :=
        nativeD5OriginalKappaWindowStructureScalar_inside K c i hi I (A j k) y
      exact scalar.trans
        (congrArg (fun a : Bκ => A j k * a)
          (nativeD5OriginalKappaWindowFreeRingCoordinates_reads K c i hi I n x k).symm)

#print axioms nativeD5OriginalKappaWindowRectangularHom_ringCoordinate
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
