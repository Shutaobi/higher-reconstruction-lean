import D5ActualMeetCoefficientAbsorption
import D5ActualPublishedClosedFibreWindowMatrixEnd
import D5ActualPublishedClosedFibreSameOldUFaceScalar

/-! The actual meet restriction of the original free product on W_I
maps to the free product on the smaller, literal fibre face W_J,
using the original categorical projections and actual absorption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable {I J : Finset (Option (Fin 5))} (h : I ⊆ J) (n : ℕ)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Vκ" => publishedClosedFibreFiniteOpen K c i hi J
local notation "Oκ" => nativeStructureModule Xκ
local notation "Fσ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Fτ" => nativeD5OriginalKappaWindowFreeFamily K c i hi J n
local notation "Pσ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Pτ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi J n

def nativeD5OriginalKappaWindowFreeRestrictHom :
    nativeActualMeetCoefficientSheaf Vκ Pσ ⟶ Pτ :=
  let a := nativeActualMeetCoefficientAbsorption Wκ Vκ
    (actualPublishedKappaFiniteWindow_le K c i hi h) Oκ
  Limits.Pi.lift (fun j => nativeActualMeetCoefficientModuleMap Vκ (Limits.Pi.π Fσ j) ≫ a.inv)

theorem nativeD5OriginalKappaWindowFreeRestrictHom_reads
    (Z : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (x : chartSections (Z ⊓ Vκ) Pσ) (j : Fin n) :
    (Limits.Pi.π Fτ j).val.app (op Z)
        ((nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n).val.app (op Z) x) =
      (nativeActualMeetSectionsInsideEquiv Wκ (Z ⊓ Vκ)
        (inf_le_right.trans (actualPublishedKappaFiniteWindow_le K c i hi h)) Oκ).symm
        ((Limits.Pi.π Fσ j).val.app (op (Z ⊓ Vκ)) x) := by
  let X := Xκ
  let L : X.Modules := nativeActualMeetCoefficientSheaf Vκ Pσ
  let Cσ : X.Modules := nativeActualMeetCoefficientSheaf Wκ Oκ
  let Cτ : X.Modules := nativeActualMeetCoefficientSheaf Vκ Oκ
  let a := nativeActualMeetCoefficientAbsorption Wκ Vκ
    (actualPublishedKappaFiniteWindow_le K c i hi h) Oκ
  let π : Pσ ⟶ Cσ := Limits.Pi.π Fσ j
  let m : L ⟶ nativeActualMeetCoefficientSheaf Vκ Cσ :=
    nativeActualMeetCoefficientModuleMap Vκ π
  have hπ : nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n ≫ Limits.Pi.π Fτ j =
      m ≫ a.inv :=
    Limits.Pi.lift_π
      (fun k => nativeActualMeetCoefficientModuleMap Vκ (Limits.Pi.π Fσ k) ≫ a.inv) j
  have heval :
      (Limits.Pi.π Fτ j).val.app (op Z)
          ((nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n).val.app (op Z) x) =
        a.inv.val.app (op Z) (m.val.app (op Z) x) :=
    congrArg (fun f : L ⟶ Cτ => f.val.app (op Z) x) hπ
  exact heval.trans
    (nativeActualMeetCoefficientAbsorption_inv_sections Wκ Vκ
      (actualPublishedKappaFiniteWindow_le K c i hi h) Oκ Z (m.val.app (op Z) x))

#print axioms nativeD5OriginalKappaWindowFreeRestrictHom
#print axioms nativeD5OriginalKappaWindowFreeRestrictHom_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
