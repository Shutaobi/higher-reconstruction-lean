import HigherReconstruction.DiagonalBRTVNativeKbSignedShiftOneDerivedFac31

/-! The native shift comparison via the literal K^b factor agrees
with the direct qAc-qPerf comparison, including the comparison on
the same suspension object. This only pastes the actual equalities
of functors, not any choice of triangulation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u v w

private theorem nativeShiftEqToIso_hom_app31
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (h : F = G) (X : C) :
    (eqToIso h).hom.app X = eqToHom (congrArg (fun K : C ⥤ D => K.obj X) h) := by
  cases h
  rfl

private theorem nativeShiftEqToIso_inv_app31
    {C : Type u} {D : Type v} [Category C] [Category D]
    {F G : C ⥤ D} (h : F = G) (X : C) :
    (eqToIso h).inv.app X = eqToHom (congrArg (fun K : C ⥤ D => K.obj X) h.symm) := by
  cases h
  rfl

private theorem nativeShiftFunctor_eqToHom31
    {C : Type u} {D : Type v} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h
  exact CategoryTheory.Functor.map_id F X

private theorem nativeShiftEqToHom_trans31
    {D : Type v} [Category D] {X Y Z : D} (a : X = Y) (b : Y = Z) :
    eqToHom a ≫ eqToHom b = eqToHom (a.trans b) := by
  cases a
  cases b
  exact Category.id_comp _

private theorem nativeShiftFac_paste31
    {C : Type u} {K : Type v} {D : Type w} [Category C] [Category K] [Category D]
    (Q : C ⥤ K) (J : K ⥤ D) (L : C ⥤ D)
    (S : C ⥤ C) (V : K ⥤ K) (U : D ⥤ D)
    (hQ : Q ⋙ J = L) (hA : Q ⋙ V = S ⋙ Q)
    (hT : V ⋙ J = J ⋙ U) (hE : L ⋙ U = S ⋙ L) (X : C) :
    J.map ((eqToIso hA).inv.app X) ≫ (eqToIso hT).hom.app (Q.obj X) ≫
      U.map ((eqToIso hQ).hom.app X) =
      (eqToIso hQ).hom.app (S.obj X) ≫ (eqToIso hE).inv.app X := by
  simp only [nativeShiftEqToIso_hom_app31, nativeShiftEqToIso_inv_app31,
    nativeShiftFunctor_eqToHom31, nativeShiftEqToHom_trans31]

variable (R : Type u) [CommRing R]
local notation "Qk" => chainToKb R
local notation "Jn" => (kbToDerived R ⋙ qPerf31 R)
local notation "Ln" => (qAc R ⋙ qPerf31 R)
local notation "Sr" => nativeShiftBoundedFunctor31 R 1
local notation "Vk" => actualNativeKbShiftOne31 R
local notation "Ud" => actualNativeQPerfShiftOne31 R

private theorem nativeKbToSecond_fac_eq31 : (Qk) ⋙ (Jn) = (Ln) := by
  rw [← Functor.assoc, chainToKb_kbToDerived]

def actualNativeKbToSecondFacIso31 : (Qk) ⋙ (Jn) ≅ (Ln) :=
  eqToIso (nativeKbToSecond_fac_eq31 R)

theorem actualNativeKbShiftOne_compareDoubleQuotient31 (X : BoundedCoh R) :
    let a := eqToIso (actualNativeKbShiftOne_fac31 R)
    let t := eqToIso (actualNativeKbShiftOne_toSecond31 R)
    let z := actualNativeKbToSecondFacIso31 R
    (Jn).map (a.inv.app X) ≫ t.hom.app ((Qk).obj X) ≫
      (Ud).map (z.hom.app X) =
      z.hom.app ((Sr).obj X) ≫ (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app X := by
  let hQ : (Qk) ⋙ (Jn) = (Ln) := nativeKbToSecond_fac_eq31 R
  let hA : (Qk) ⋙ (Vk) = (Sr) ⋙ (Qk) := actualNativeKbShiftOne_fac31 R
  let hT : (Vk) ⋙ (Jn) = (Jn) ⋙ (Ud) := actualNativeKbShiftOne_toSecond31 R
  let hE : (Ln) ⋙ (Ud) = (Sr) ⋙ (Ln) := calc
    _ = ((Qk) ⋙ (Jn)) ⋙ (Ud) :=
      congrArg (fun H : BoundedCoh R ⥤ SecondDerived31 R => H ⋙ (Ud)) hQ.symm
    _ = (Qk) ⋙ ((Jn) ⋙ (Ud)) := Functor.assoc _ _ _
    _ = (Qk) ⋙ ((Vk) ⋙ (Jn)) :=
      congrArg (fun H : Kbounded R ⥤ SecondDerived31 R => (Qk) ⋙ H) hT.symm
    _ = ((Qk) ⋙ (Vk)) ⋙ (Jn) := (Functor.assoc _ _ _).symm
    _ = ((Sr) ⋙ (Qk)) ⋙ (Jn) :=
      congrArg (fun H : BoundedCoh R ⥤ Kbounded R => H ⋙ (Jn)) hA
    _ = (Sr) ⋙ ((Qk) ⋙ (Jn)) := Functor.assoc _ _ _
    _ = _ := congrArg (fun H : BoundedCoh R ⥤ SecondDerived31 R => (Sr) ⋙ H) hQ
  have he : actualNativeDoubleQuotientShiftOneFacIso31 R = eqToIso hE := rfl
  change (Jn).map ((eqToIso hA).inv.app X) ≫ (eqToIso hT).hom.app ((Qk).obj X) ≫
      (Ud).map ((eqToIso hQ).hom.app X) =
      (eqToIso hQ).hom.app ((Sr).obj X) ≫ (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app X
  rw [he]
  exact nativeShiftFac_paste31 (Qk) (Jn) (Ln) (Sr) (Vk) (Ud) hQ hA hT hE X

#print axioms actualNativeKbToSecondFacIso31
#print axioms actualNativeKbShiftOne_compareDoubleQuotient31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
