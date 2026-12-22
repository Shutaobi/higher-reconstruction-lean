import HigherReconstruction.DiagonalBRTVNativeKbStandardTriangle31
import HigherReconstruction.DiagonalBRTVLiteralStalkShiftOneSignNormalization21

/-! The last arrow of the actual standard Kb triangle for the stalk
map g has the same image under the installed [1] comparison as the
positive native stalk-cone projection. The original object tags and
the actual double-quotient factorization are retained. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory SYStalk.StalkBounded
universe u v w
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem kbConeImage_eqToIso_inv_app31
    {C : Type u} {D : Type v} [Category C] [Category D] {F G : C ⥤ D}
    (e : F = G) (X : C) (h : G.obj X = F.obj X) :
    (eqToIso e).inv.app X = eqToHom h := by
  cases e
  rfl

private theorem kbConeImage_eqToIso_hom_app31
    {C : Type u} {D : Type v} [Category C] [Category D] {F F' G : C ⥤ D}
    (e : F = G) (e' : F' = G) (X : C) (h : F.obj X = F'.obj X) :
    (eqToIso e).hom.app X = eqToHom h ≫ (eqToIso e').hom.app X := by
  cases e
  cases e'
  change (𝟙 (F.obj X)) = 𝟙 (F.obj X) ≫ 𝟙 (F.obj X)
  exact (Category.id_comp _).symm

variable (R : Type u) [CommRing R]
local notation "Qk" => chainToKb R
local notation "Jn" => (kbToDerived R ⋙ qPerf31 R)
local notation "Ln" => (qAc R ⋙ qPerf31 R)
local notation "Sh" => nativeShiftBoundedFunctor31 R 1
local notation "Ud" => actualNativeQPerfShiftOne31 R

private theorem actualNativeKbInstalledShiftOne_marker_toSecond31 (X : BoundedCoh R) :
    let t := eqToIso (actualNativeKbInstalledShiftFunctor_one_toSecond31 R)
    let z := actualNativeKbToSecondFacIso31 R
    t.hom.app ((Qk).obj X) ≫ (Ud).map (z.hom.app X) =
      z.hom.app ((Sh).obj X) ≫ (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app X := by
  let t := eqToIso (actualNativeKbInstalledShiftFunctor_one_toSecond31 R)
  let t₀ := eqToIso (actualNativeKbShiftOne_toSecond31 R)
  let a := eqToIso (actualNativeKbShiftOne_fac31 R)
  let z := actualNativeKbToSecondFacIso31 R
  let Y := (Qk).obj ((Sh).obj X)
  have ht : t.hom.app ((Qk).obj X) = t₀.hom.app ((Qk).obj X) :=
    (kbConeImage_eqToIso_hom_app31 (actualNativeKbInstalledShiftFunctor_one_toSecond31 R)
      (actualNativeKbShiftOne_toSecond31 R) ((Qk).obj X) rfl).trans (Category.id_comp _)
  have ha : a.inv.app X = 𝟙 Y :=
    kbConeImage_eqToIso_inv_app31 (actualNativeKbShiftOne_fac31 R) X rfl
  have ha' : (Jn).map (a.inv.app X) = 𝟙 ((Jn).obj Y) :=
    (congrArg (fun f : Y ⟶ Y => (Jn).map f) ha).trans ((Jn).map_id Y)
  have h₀ : (Jn).map (a.inv.app X) ≫ t₀.hom.app ((Qk).obj X) ≫ (Ud).map (z.hom.app X) =
      z.hom.app ((Sh).obj X) ≫ (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app X :=
    actualNativeKbShiftOne_compareDoubleQuotient31 R X
  change t.hom.app ((Qk).obj X) ≫ (Ud).map (z.hom.app X) =
    z.hom.app ((Sh).obj X) ≫ (actualNativeDoubleQuotientShiftOneFacIso31 R).inv.app X
  let j₀ : (Jn).obj Y ⟶ (Ud).obj ((Ln).obj X) :=
    t₀.hom.app ((Qk).obj X) ≫ (Ud).map (z.hom.app X)
  calc
    _ = j₀ := congrArg (fun f => f ≫ (Ud).map (z.hom.app X)) ht
    _ = 𝟙 ((Jn).obj Y) ≫ j₀ := (Category.id_comp j₀).symm
    _ = (Jn).map (a.inv.app X) ≫ j₀ :=
      congrArg (fun f : (Jn).obj Y ⟶ (Jn).obj Y => f ≫ j₀) ha'.symm
    _ = _ := h₀

theorem literalStalkConeKbStandard_last_toSecond31 {A B : Coh R}
    (g : A.M →ₗ[R] B.M) :
    letI := actualNativeKbHasShift31 R
    let X := object A
    let Y := object B
    let f : X ⟶ Y := SYStalk.StalkComplex.morphism (M:=A) (N:=B) g
    let t := actualNativeKbStandardTriangle31 f
    let κ := eqToIso (actualNativeKbInstalledShiftFunctor_one_toSecond31 R)
    let z := actualNativeKbToSecondFacIso31 R
    let η := actualNativeDoubleQuotientShiftOneFacIso31 R
    (Jn).map t.mor₃ ≫ κ.hom.app t.obj₁ ≫ (Ud).map (z.hom.app X) =
      z.hom.app (ordinaryStalkCone31 g) ≫ (Ln).map (ordinaryStalkConePositiveSourceProjection21 g) ≫ η.inv.app X := by
  letI := actualNativeKbHasShift31 R
  let X := object A
  let C : BoundedCoh R := ordinaryStalkCone31 g
  let p : C ⟶ (Sh).obj X := ordinaryStalkConePositiveSourceProjection21 g
  let κ := eqToIso (actualNativeKbInstalledShiftFunctor_one_toSecond31 R)
  let z := actualNativeKbToSecondFacIso31 R
  let η := actualNativeDoubleQuotientShiftOneFacIso31 R
  have hnat : (Jn).map ((Qk).map p) ≫ z.hom.app ((Sh).obj X) =
      z.hom.app C ≫ (Ln).map p := z.hom.naturality p
  have hκ : κ.hom.app ((Qk).obj X) ≫ (Ud).map (z.hom.app X) =
      z.hom.app ((Sh).obj X) ≫ η.inv.app X :=
    actualNativeKbInstalledShiftOne_marker_toSecond31 R X
  change (Jn).map ((Qk).map p) ≫ κ.hom.app ((Qk).obj X) ≫ (Ud).map (z.hom.app X) =
    z.hom.app C ≫ (Ln).map p ≫ η.inv.app X
  calc
    _ = (Jn).map ((Qk).map p) ≫ z.hom.app ((Sh).obj X) ≫ η.inv.app X :=
      congrArg (fun f => (Jn).map ((Qk).map p) ≫ f) hκ
    _ = ((Jn).map ((Qk).map p) ≫ z.hom.app ((Sh).obj X)) ≫ η.inv.app X :=
      (Category.assoc _ _ _).symm
    _ = (z.hom.app C ≫ (Ln).map p) ≫ η.inv.app X :=
      congrArg (fun f => f ≫ η.inv.app X) hnat
    _ = _ := Category.assoc _ _ _

#print axioms literalStalkConeKbStandard_last_toSecond31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
