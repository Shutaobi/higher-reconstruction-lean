import D5ActualPublishedClosedFibreWindowFreeRestrictHom
import D5ActualPublishedClosedFibreWindowFreeSectionsEquiv

/-! The original fibre-face arrow on the actual free products is an
isomorphism after meeting with that face. Bijectivity is proved on
all actual subopens with the two verified product evaluations. -/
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
local notation "Pσ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n
local notation "Pτ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi J n

theorem nativeD5OriginalKappaWindowFreeRestrictHom_bijective
    (Z : (publishedCompletedFieldFibre K c i hi (residue c)).Opensᵒᵖ) :
    Function.Bijective
      (fun x : chartSections Z.unop (nativeActualMeetCoefficientSheaf Vκ Pσ) =>
        (nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n).val.app Z x) := by
  let T := Z.unop ⊓ Vκ
  let l : T ≤ Wκ := (inf_le_right : T ≤ Vκ).trans (actualPublishedKappaFiniteWindow_le K c i hi h)
  let e := nativeActualMeetSectionsInsideEquiv Wκ T l Oκ
  let f := nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n
  let qI := nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n T
  let qJ := nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi J n Z.unop
  have read (x : chartSections T Pσ) (j : Fin n) :
      qJ (f.val.app Z x) j = e.symm (qI x j) :=
    nativeD5OriginalKappaWindowFreeRestrictHom_reads K c i hi h n Z.unop x j
  constructor
  · intro x y hxy
    apply qI.injective
    funext j
    exact e.symm.injective
      ((read x j).symm.trans
        ((congrArg (fun z : chartSections Z.unop Pτ => qJ z j) hxy).trans (read y j)))
  · intro y
    let v (j : Fin n) := e (qJ y j)
    let x : chartSections T Pσ := qI.symm v
    refine ⟨x, qJ.injective ?_⟩
    funext j
    change qJ (f.val.app Z x) j = qJ y j
    calc
      _ = e.symm (qI x j) := read x j
      _ = e.symm (v j) :=
        congrArg (fun z => e.symm (z j)) (qI.apply_symm_apply v)
      _ = _ := e.symm_apply_apply (qJ y j)

def nativeD5OriginalKappaWindowFreeRestrictIso :
    nativeActualMeetCoefficientSheaf Vκ Pσ ≅ Pτ :=
  nativeActualModuleIsoOfSectionBijective (nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n)
    (nativeD5OriginalKappaWindowFreeRestrictHom_bijective K c i hi h n)

theorem nativeD5OriginalKappaWindowFreeRestrictIso_hom :
    (nativeD5OriginalKappaWindowFreeRestrictIso K c i hi h n).hom =
      nativeD5OriginalKappaWindowFreeRestrictHom K c i hi h n := rfl

#print axioms nativeD5OriginalKappaWindowFreeRestrictHom_bijective
#print axioms nativeD5OriginalKappaWindowFreeRestrictIso
#print axioms nativeD5OriginalKappaWindowFreeRestrictIso_hom
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
