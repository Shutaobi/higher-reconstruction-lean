import HigherReconstruction.DiagonalBRTVNativeTargetConeRotationKbIso31

/-! Both marked squares of the literal one-step cone rotation in the
original K^b. The last arrow is the same shifted stalk map followed
by the actual negative involution, not an unmarked H⁰ class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (Kbounded chainToKb)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeTargetRotationKb_middle31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (chainToKb R).map
      (actualNativeChainConeTargetInclusion31 (actualNativeChainConeTargetInclusion31 f)) ≫
      (actualNativeTargetRotationKbIso31 f).hom =
        (chainToKb R).map (actualNativeChainConeSourceProjection31 f) := by
  let C := chainCone31 f
  let D := actualNativeRotationCone31 f
  let X := nativeShift31 A 1
  let q : BoundedCoh R ⥤ Kbounded R := chainToKb R
  let j : C ⟶ D := actualNativeChainConeTargetInclusion31 (actualNativeChainConeTargetInclusion31 f)
  let p : D ⟶ X := actualNativeRotationProject31 f
  let w : C ⟶ X := actualNativeChainConeSourceProjection31 f
  change q.map j ≫ q.map p = q.map w
  calc
    _ = q.map (j ≫ p) := (CategoryTheory.Functor.map_comp q j p).symm
    _ = _ := congrArg (fun h : C ⟶ X => q.map h) (actualNativeRotationProject_middle31 f)

open SYStalk.StalkBounded in
theorem literalStalkConeRotationKb_last21 {M N : Coh R} (g : M.M →ₗ[R] N.M) :
    let f : object M ⟶ object N := SYStalk.StalkComplex.morphism (M:=M) (N:=N) g
    (actualNativeTargetRotationKbIso31 f).hom ≫
      (chainToKb R).map ((nativeShiftBoundedFunctor31 R 1).map f ≫ (literalStalkShiftOneNegIso21 N).hom) =
        (chainToKb R).map (actualNativeChainConeSourceProjection31 (actualNativeChainConeTargetInclusion31 f)) := by
  let f : object M ⟶ object N := SYStalk.StalkComplex.morphism (M:=M) (N:=N) g
  let D := actualNativeRotationCone31 f
  let X := nativeShift31 (object M) 1
  let Y := nativeShift31 (object N) 1
  let q : BoundedCoh R ⥤ Kbounded R := chainToKb R
  let e : q.obj D ≅ q.obj X := actualNativeTargetRotationKbIso31 f
  let j : X ⟶ D := actualNativeRotationSection31 f
  let w : D ⟶ Y := actualNativeChainConeSourceProjection31 (actualNativeChainConeTargetInclusion31 f)
  let r : X ⟶ Y := (nativeShiftBoundedFunctor31 R 1).map f ≫ (literalStalkShiftOneNegIso21 N).hom
  have hr : j ≫ w = r := literalStalkConeRotationSection_signedSource21 g
  have he : q.map r = e.inv ≫ q.map w := by
    change q.map r = q.map j ≫ q.map w
    exact (congrArg (fun a : X ⟶ Y => q.map a) hr).symm.trans (CategoryTheory.Functor.map_comp q j w)
  change e.hom ≫ q.map r = q.map w
  calc
    _ = e.hom ≫ e.inv ≫ q.map w := congrArg (fun a : q.obj X ⟶ q.obj Y => e.hom ≫ a) he
    _ = (e.hom ≫ e.inv) ≫ q.map w := (Category.assoc _ _ _).symm
    _ = _ := by rw [e.hom_inv_id, Category.id_comp]

#print axioms actualNativeTargetRotationKb_middle31
#print axioms literalStalkConeRotationKb_last21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
