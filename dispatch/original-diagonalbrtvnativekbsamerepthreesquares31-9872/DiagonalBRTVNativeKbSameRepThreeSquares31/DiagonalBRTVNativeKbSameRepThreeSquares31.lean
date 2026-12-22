import HigherReconstruction.DiagonalBRTVNativeChainConeHomotopyMarkedIso31
import HigherReconstruction.DiagonalBRTVNativeKbHasShift31

/-! A fixed native homotopy gives all three marked comparison squares
on the original K^b labels. The comparison is the old literal cone
isomorphism, with identities at the end labels and the positive
projection into the already installed signed [1]. No Triangle
value, repletion, or distinguishedness hypothesis is needed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

local notation "Qk" => chainToKb R

theorem actualNativeKbSameRep_firstSquare31 (f g : A ⟶ B)
    (h : NativeHomotopic (A:=A) (B:=B) f g) :
    (Qk).map f ≫ 𝟙 ((Qk).obj B) = 𝟙 ((Qk).obj A) ≫ (Qk).map g := by
  rw [Category.comp_id, Category.id_comp]
  exact (chainToKb_map_eq_iff f g).mpr h

variable (f g : A ⟶ B)
variable (H : ∀ i : ℤ, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
variable (hH : ∀ i x, f.app (i+1) x - g.app (i+1) x =
  B.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x))

def actualNativeKbSameRepConeIso31 :
    (Qk).obj (chainCone31 f) ≅ (Qk).obj (chainCone31 g) :=
  (Qk).mapIso (actualNativeChainConeHomotopyMarkedIso31 f g H hH)

theorem actualNativeKbSameRep_secondSquare31 :
    (Qk).map (actualNativeChainConeTargetInclusion31 f) ≫
        (actualNativeKbSameRepConeIso31 f g H hH).hom =
      𝟙 ((Qk).obj B) ≫ (Qk).map (actualNativeChainConeTargetInclusion31 g) := by
  calc
    _ = (Qk).map (actualNativeChainConeTargetInclusion31 f ≫
          (actualNativeChainConeHomotopyMarkedIso31 f g H hH).hom) :=
      ((Qk).map_comp _ _).symm
    _ = (Qk).map (actualNativeChainConeTargetInclusion31 g) :=
      congrArg (fun x : B ⟶ chainCone31 g => (Qk).map x)
        (actualNativeChainConeHomotopyMarkedIso_target31 f g H hH)
    _ = _ := (Category.id_comp _).symm

theorem actualNativeKbSameRep_thirdSquare31 :
    (Qk).map (actualNativeChainConeSourceProjection31 f) ≫
        (actualNativeKbInstalledShiftFunctor31 R 1).map (𝟙 ((Qk).obj A)) =
      (actualNativeKbSameRepConeIso31 f g H hH).hom ≫
        (Qk).map (actualNativeChainConeSourceProjection31 g) := by
  calc
    _ = (Qk).map (actualNativeChainConeSourceProjection31 f) := by
      let S : Kbounded R ⥤ Kbounded R := actualNativeKbInstalledShiftFunctor31 R 1
      let X : Kbounded R := (Qk).obj A
      let p : (Qk).obj (chainCone31 f) ⟶ S.obj X :=
        (Qk).map (actualNativeChainConeSourceProjection31 f)
      exact
        (congrArg (fun v : S.obj X ⟶ S.obj X => p ≫ v)
          (CategoryTheory.Functor.map_id S X)).trans
          (CategoryTheory.Category.comp_id p)
    _ = (Qk).map ((actualNativeChainConeHomotopyMarkedIso31 f g H hH).hom ≫
          actualNativeChainConeSourceProjection31 g) :=
      congrArg (fun x : chainCone31 f ⟶ nativeShift31 A 1 => (Qk).map x)
        (actualNativeChainConeHomotopyMarkedIso_source31 f g H hH).symm
    _ = _ := (Qk).map_comp _ _

#print axioms actualNativeKbSameRep_firstSquare31
#print axioms actualNativeKbSameRepConeIso31
#print axioms actualNativeKbSameRep_secondSquare31
#print axioms actualNativeKbSameRep_thirdSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
