import HigherReconstruction.HR67NativeMarkedP1OOneOverlapTransition
import D5ActualUnitInclusionFromGlobalSection

/-! The actual positive degree-one overlap change, now an isomorphism
of the genuine structure module on the common open. Its two arrows
are read on every actual open as multiplication by t and t⁻¹. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (R : Type u) [CommRing R]

local instance nativeSameFMarkedP1CommonModuleChartCommRing (W : (lineCommon R).Opens) :
    CommRing (chartRing W) :=
  inferInstanceAs (CommRing ((lineCommon R).presheaf.obj (op W)))

private def nativeSameFMarkedP1OOneOrientedUnit (inverse : Bool) (W : (lineCommon R).Opens) :
    (chartRing W)ˣ :=
  match inverse with
  | false => nativeSameFMarkedP1OOneOverlapTransition R W
  | true => (nativeSameFMarkedP1OOneOverlapTransition R W)⁻¹

private theorem nativeSameFMarkedP1OOneOrientedUnit_face (inverse : Bool)
    (U W : (lineCommon R).Opens) (h : W ≤ U) :
    Units.map (((lineCommon R).presheaf.map (homOfLE h).op).hom.toMonoidHom)
        (nativeSameFMarkedP1OOneOrientedUnit R inverse U) =
      nativeSameFMarkedP1OOneOrientedUnit R inverse W := by
  cases inverse
  · exact nativeSameFMarkedP1OOneOverlapTransition_face R U W h
  · let t := nativeSameFMarkedP1OOneOverlapTransition R U
    let d := Units.map (((lineCommon R).presheaf.map (homOfLE h).op).hom.toMonoidHom)
    exact (map_inv d t).trans
      (congrArg (fun z : (chartRing W)ˣ => z⁻¹) (nativeSameFMarkedP1OOneOverlapTransition_face R U W h))

def nativeSameFMarkedP1OOneOverlapModuleMap (inverse : Bool) :
    nativeStructureModule (lineCommon R) ⟶ nativeStructureModule (lineCommon R) :=
  nativeActualUnitInclusionOfSection (nativeStructureModule (lineCommon R))
    (show chartSections (⊤ : (lineCommon R).Opens) (nativeStructureModule (lineCommon R)) from
      (nativeSameFMarkedP1OOneOrientedUnit R inverse (⊤ : (lineCommon R).Opens) : chartRing ⊤))

private theorem nativeSameFMarkedP1OOneOverlapModuleMap_oriented (inverse : Bool)
    (W : (lineCommon R).Opens) (r : chartRing W) :
    (show chartRing W from (nativeSameFMarkedP1OOneOverlapModuleMap R inverse).val.app (op W) r) =
      (nativeSameFMarkedP1OOneOrientedUnit R inverse W : chartRing W) * r := by
  let O := nativeStructureModule (lineCommon R)
  let a : chartRing (⊤ : (lineCommon R).Opens) :=
    (nativeSameFMarkedP1OOneOrientedUnit R inverse (⊤ : (lineCommon R).Opens) : chartRing ⊤)
  let t : chartRing W := nativeSameFMarkedP1OOneOrientedUnit R inverse W
  let g : chartRing W →ₗ[chartRing W] chartRing W :=
    ((nativeSameFMarkedP1OOneOverlapModuleMap R inverse).val.app (op W)).hom
  have read : g 1 = t := by
    calc
      _ = (show chartRing W from nativeActualSectionsRestriction ⊤ W le_top O a) :=
        nativeActualUnitInclusionOfSection_reads O a W
      _ = _ :=
        congrArg (fun z : (chartRing W)ˣ => (z : chartRing W))
          (nativeSameFMarkedP1OOneOrientedUnit_face R inverse ⊤ W le_top)
  have lin := g.map_smul r (1 : chartRing W)
  change g (r * 1) = r * g 1 at lin
  change g r = t * r
  calc
    _ = r * t := by simpa only [mul_one, read] using lin
    _ = _ := mul_comm _ _

def nativeSameFMarkedP1OOneOverlapModuleIso :
    nativeStructureModule (lineCommon R) ≅ nativeStructureModule (lineCommon R) where
  hom := nativeSameFMarkedP1OOneOverlapModuleMap R false
  inv := nativeSameFMarkedP1OOneOverlapModuleMap R true
  hom_inv_id := by
    apply nativeActualUnitArrow_eq_of_globalUnit (nativeStructureModule (lineCommon R))
    let W : (lineCommon R).Opens := ⊤
    let t := nativeSameFMarkedP1OOneOverlapTransition R W
    let p : chartRing W → chartRing W := fun x =>
      (nativeSameFMarkedP1OOneOverlapModuleMap R false).val.app (op W) x
    let q : chartRing W → chartRing W := fun x =>
      (nativeSameFMarkedP1OOneOverlapModuleMap R true).val.app (op W) x
    have hp : p 1 = t.val * 1 := nativeSameFMarkedP1OOneOverlapModuleMap_oriented R false W 1
    have hq (x : chartRing W) : q x = t.inv * x :=
      nativeSameFMarkedP1OOneOverlapModuleMap_oriented R true W x
    change q (p 1) = (1 : chartRing W)
    calc
      _ = q (t.val * 1) := congrArg q hp
      _ = t.inv * (t.val * 1) := hq _
      _ = _ := by simpa only [mul_one] using t.inv_val
  inv_hom_id := by
    apply nativeActualUnitArrow_eq_of_globalUnit (nativeStructureModule (lineCommon R))
    let W : (lineCommon R).Opens := ⊤
    let t := nativeSameFMarkedP1OOneOverlapTransition R W
    let p : chartRing W → chartRing W := fun x =>
      (nativeSameFMarkedP1OOneOverlapModuleMap R false).val.app (op W) x
    let q : chartRing W → chartRing W := fun x =>
      (nativeSameFMarkedP1OOneOverlapModuleMap R true).val.app (op W) x
    have hq : q 1 = t.inv * 1 := nativeSameFMarkedP1OOneOverlapModuleMap_oriented R true W 1
    have hp (x : chartRing W) : p x = t.val * x :=
      nativeSameFMarkedP1OOneOverlapModuleMap_oriented R false W x
    change p (q 1) = (1 : chartRing W)
    calc
      _ = p (t.inv * 1) := congrArg p hq
      _ = t.val * (t.inv * 1) := hp _
      _ = _ := by simpa only [mul_one] using t.val_inv

theorem nativeSameFMarkedP1OOneOverlapModuleIso_hom_reads
    (W : (lineCommon R).Opens) (r : chartRing W) :
    (show chartRing W from (nativeSameFMarkedP1OOneOverlapModuleIso R).hom.val.app (op W) r) =
      (nativeSameFMarkedP1OOneOverlapTransition R W : chartRing W) * r :=
  nativeSameFMarkedP1OOneOverlapModuleMap_oriented R false W r

theorem nativeSameFMarkedP1OOneOverlapModuleIso_inv_reads
    (W : (lineCommon R).Opens) (r : chartRing W) :
    (show chartRing W from (nativeSameFMarkedP1OOneOverlapModuleIso R).inv.val.app (op W) r) =
      (nativeSameFMarkedP1OOneOverlapTransition R W).inv * r :=
  nativeSameFMarkedP1OOneOverlapModuleMap_oriented R true W r

#print axioms nativeSameFMarkedP1OOneOverlapModuleIso
#print axioms nativeSameFMarkedP1OOneOverlapModuleIso_hom_reads
#print axioms nativeSameFMarkedP1OOneOverlapModuleIso_inv_reads
end HigherReconstruction.D5ActualAffine
end
