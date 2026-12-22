import HigherReconstruction.HR67SameFFiniteCechBaseCutSignedCoordinates
import HigherReconstruction.HR67SameFFiniteStructureCechSheafEvalTupleIso

/-! The literal coordinates on the cut cover are bijective in every
degree. Inverting each original section isomorphism, then using the
actual evaluation-product inverse, recovers a section of the same
pushed sheaf product. No product or chart is reselected. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

theorem nativeSameFFiniteCechBaseCutCoordinates_bijective (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (n : ℕ) :
    Function.Bijective (nativeSameFFiniteCechBaseCutCoordinates f W n) := by
  let Y := f ⁻¹ᵁ W
  let T := nativeSameFFiniteCechSheafEvalTupleIso X Y n
  let t := T.toLinearEquiv
  let e (q : Intersection (nativeSameFFiniteAffineSize X) n) :=
    nativeSameFFiniteCechBaseCutSectionIso f W q.val
  constructor
  · intro x y h
    apply t.injective
    funext q
    let V := nativeSameFFiniteCechStructureSlotOpen X q.val
    let S := (V.ι ≫ f) ⁻¹ᵁ W
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W q.val
    let p := ((nativeSameFFiniteStructureCechSheafProj X n q).val.app (op Y)).hom
    have hx := nativeSameFFiniteCechSheafEvalTupleIso_apply X Y n x q
    have hy := nativeSameFFiniteCechSheafEvalTupleIso_apply X Y n y q
    have hq : (e q).hom.hom (p x) = (e q).hom.hom (p y) := congrFun h q
    have hl (z : Γ(V, S)) : (e q).inv.hom ((e q).hom.hom z) = z :=
      congrArg (fun g : Γ(V, S) ⟶ Γ(V, S) => g.hom z) (e q).hom_inv_id
    have hp : p x = p y := (hl (p x)).symm.trans
      ((congrArg (fun z : Γ(Y.toScheme, C) => (e q).inv.hom z) hq).trans (hl (p y)))
    exact hx.trans (hp.trans hy.symm)
  · intro y
    let z : (nativeSameFFiniteCechSheafTupleFan X Y n).pt := fun q => (e q).inv.hom (y q)
    obtain ⟨x, hx⟩ := t.surjective z
    refine ⟨x, ?_⟩
    funext q
    let V := nativeSameFFiniteCechStructureSlotOpen X q.val
    let S := (V.ι ≫ f) ⁻¹ᵁ W
    let C := nativeSameFFiniteCechBaseCutSlotOpen f W q.val
    have hp := nativeSameFFiniteCechSheafEvalTupleIso_apply X Y n x q
    have hq : (T.hom.hom x) q = (e q).inv.hom (y q) := congrFun hx q
    have hr : (e q).hom.hom ((e q).inv.hom (y q)) = y q :=
      congrArg (fun g : Γ(Y.toScheme, C) ⟶ Γ(Y.toScheme, C) => g.hom (y q))
        (e q).inv_hom_id
    exact (congrArg (fun a : Γ(V, S) => (e q).hom.hom a) (hp.symm.trans hq)).trans hr

#print axioms nativeSameFFiniteCechBaseCutCoordinates_bijective
end HigherReconstruction.D5ActualAffine
end
