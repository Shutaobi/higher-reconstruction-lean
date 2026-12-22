import HigherReconstruction.HR67SameFFiniteCechBaseCutProductBijective

/-! The product comparison at the same base open is additive in each
degree. Its forward map is literally the checked original coordinates. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteCechBaseCutCoordinatesAddHom (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteStructureCechSheafCochains X n)) →+
      ((q : Intersection (nativeSameFFiniteAffineSize X) n) →
        Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W q.val)) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  refine
    { toFun := nativeSameFFiniteCechBaseCutCoordinates f W n
      map_zero' := ?_
      map_add' := ?_ }
  · funext q
    let p := ((F.map (nativeSameFFiniteStructureCechSheafProj X n q)).val.app (op W)).hom
    let e := (nativeSameFFiniteCechBaseCutSectionIso f W q.val).hom.hom
    change e (p 0) = 0
    exact (congrArg (fun z => e z) p.map_zero).trans e.map_zero
  · intro x y
    funext q
    let p := ((F.map (nativeSameFFiniteStructureCechSheafProj X n q)).val.app (op W)).hom
    let e := (nativeSameFFiniteCechBaseCutSectionIso f W q.val).hom.hom
    change e (p (x + y)) = e (p x) + e (p y)
    exact (congrArg (fun z => e z) (p.map_add x y)).trans (e.map_add (p x) (p y))

def nativeSameFFiniteCechBaseCutCoordinatesAddEquiv (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteStructureCechSheafCochains X n)) ≃+
      ((q : Intersection (nativeSameFFiniteAffineSize X) n) →
        Γ((f ⁻¹ᵁ W).toScheme, nativeSameFFiniteCechBaseCutSlotOpen f W q.val)) :=
  AddEquiv.ofBijective (nativeSameFFiniteCechBaseCutCoordinatesAddHom f W n)
    (nativeSameFFiniteCechBaseCutCoordinates_bijective f W n)

theorem nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_apply (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ)
    (x : chartSections W ((nativeSameFActualModuleDirectImageFunctor f).obj
      (nativeSameFFiniteStructureCechSheafCochains X n))) :
    nativeSameFFiniteCechBaseCutCoordinatesAddEquiv f W n x =
      nativeSameFFiniteCechBaseCutCoordinates f W n x := rfl

#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv
#print axioms nativeSameFFiniteCechBaseCutCoordinatesAddEquiv_apply
end HigherReconstruction.D5ActualAffine
end
