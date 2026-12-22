import HigherReconstruction.DiagonalBRTVNativeKbRHomGroup31
import HigherReconstruction.DiagonalBRTVNativeKbRawChainDistribution31
import Mathlib.CategoryTheory.Preadditive.Basic

/-! The original native K^b is preadditive using the transported
groups on its own Hom types. Both laws are read through its own
representatives and the original literal composition, not through
a replacement category or an imposed product on an H^0 table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R}

local notation "Qk" => chainToKb R

theorem actualNativeKbRHomGroup_add_compRep31 (f f' : A ⟶ B) (g : B ⟶ C) :
    letI := actualNativeKbRHomGroup31 R ((Qk).obj A) ((Qk).obj B)
    letI := actualNativeKbRHomGroup31 R ((Qk).obj A) ((Qk).obj C)
    ((Qk).map f + (Qk).map f') ≫ (Qk).map g =
      ((Qk).map f ≫ (Qk).map g) + ((Qk).map f' ≫ (Qk).map g) := by
  letI := actualNativeKbRHomGroup31 R ((Qk).obj A) ((Qk).obj B)
  letI := actualNativeKbRHomGroup31 R ((Qk).obj A) ((Qk).obj C)
  calc
    _ = (Qk).map (actualNativeBoundedChainAdd31 f f') ≫ (Qk).map g :=
      congrArg (fun a : (Qk).obj A ⟶ (Qk).obj B => a ≫ (Qk).map g)
        (actualNativeKbRHomGroup_rep_add31 f f')
    _ = (Qk).map (actualNativeBoundedChainAdd31 f f' ≫ g) :=
      ((Qk).map_comp _ _).symm
    _ = (Qk).map (actualNativeBoundedChainAdd31 (f ≫ g) (f' ≫ g)) :=
      congrArg (fun a : A ⟶ C => (Qk).map a) (actualNativeBoundedChainAdd_comp31 f f' g)
    _ = (Qk).map (f ≫ g) + (Qk).map (f' ≫ g) :=
      (actualNativeKbRHomGroup_rep_add31 (f ≫ g) (f' ≫ g)).symm
    _ = _ :=
      congrArg₂ (fun a b : (Qk).obj A ⟶ (Qk).obj C => a + b)
        ((Qk).map_comp f g) ((Qk).map_comp f' g)

theorem actualNativeKbRHomGroup_comp_addRep31 (f : A ⟶ B) (g g' : B ⟶ C) :
    letI := actualNativeKbRHomGroup31 R ((Qk).obj B) ((Qk).obj C)
    letI := actualNativeKbRHomGroup31 R ((Qk).obj A) ((Qk).obj C)
    (Qk).map f ≫ ((Qk).map g + (Qk).map g') =
      ((Qk).map f ≫ (Qk).map g) + ((Qk).map f ≫ (Qk).map g') := by
  letI := actualNativeKbRHomGroup31 R ((Qk).obj B) ((Qk).obj C)
  letI := actualNativeKbRHomGroup31 R ((Qk).obj A) ((Qk).obj C)
  calc
    _ = (Qk).map f ≫ (Qk).map (actualNativeBoundedChainAdd31 g g') :=
      congrArg (fun a : (Qk).obj B ⟶ (Qk).obj C => (Qk).map f ≫ a)
        (actualNativeKbRHomGroup_rep_add31 g g')
    _ = (Qk).map (f ≫ actualNativeBoundedChainAdd31 g g') :=
      ((Qk).map_comp _ _).symm
    _ = (Qk).map (actualNativeBoundedChainAdd31 (f ≫ g) (f ≫ g')) :=
      congrArg (fun a : A ⟶ C => (Qk).map a) (actualNativeBoundedChainComp_add31 f g g')
    _ = (Qk).map (f ≫ g) + (Qk).map (f ≫ g') :=
      (actualNativeKbRHomGroup_rep_add31 (f ≫ g) (f ≫ g')).symm
    _ = _ :=
      congrArg₂ (fun a b : (Qk).obj A ⟶ (Qk).obj C => a + b)
        ((Qk).map_comp f g) ((Qk).map_comp f g')

def actualNativeKbPreadditive31 (R : Type u) [CommRing R] : Preadditive (Kbounded R) where
  homGroup := actualNativeKbRHomGroup31 R
  add_comp := by
    intro X Y Z a b c
    obtain ⟨A₀⟩ := X
    obtain ⟨B₀⟩ := Y
    obtain ⟨C₀⟩ := Z
    obtain ⟨f,rfl⟩ := (chainToKb R).map_surjective a
    obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective b
    obtain ⟨p,rfl⟩ := (chainToKb R).map_surjective c
    exact actualNativeKbRHomGroup_add_compRep31 (A:=A₀) (B:=B₀) (C:=C₀) f g p
  comp_add := by
    intro X Y Z a b c
    obtain ⟨A₀⟩ := X
    obtain ⟨B₀⟩ := Y
    obtain ⟨C₀⟩ := Z
    obtain ⟨f,rfl⟩ := (chainToKb R).map_surjective a
    obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective b
    obtain ⟨p,rfl⟩ := (chainToKb R).map_surjective c
    exact actualNativeKbRHomGroup_comp_addRep31 (A:=A₀) (B:=B₀) (C:=C₀) f g p

theorem actualNativeKbPreadditive_homGroup31 (R : Type u) [CommRing R] (X Y : Kbounded R) :
    (actualNativeKbPreadditive31 R).homGroup X Y = actualNativeKbRHomGroup31 R X Y := rfl

#print axioms actualNativeKbRHomGroup_add_compRep31
#print axioms actualNativeKbRHomGroup_comp_addRep31
#print axioms actualNativeKbPreadditive31
#print axioms actualNativeKbPreadditive_homGroup31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
