import HigherReconstruction.DiagonalBRTVNativeKbPreadditive31
import HigherReconstruction.DiagonalBRTVNativeKbRepresentativeAddition31
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Every installed integer shift on the original native K^b is
additive for its actual transported Hom group. Read the formula on
the original chain representatives and use fullness of chainToKb.
Nothing here concerns a different category or distinguished triangles. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

theorem actualNativeKbInstalledShift_map_addRep31 (r : ℤ) (f g : A ⟶ B) :
    letI := actualNativeKbPreadditive31 R
    (actualNativeKbInstalledShiftFunctor31 R r).map
        ((chainToKb R).map f + (chainToKb R).map g) =
      (actualNativeKbInstalledShiftFunctor31 R r).map ((chainToKb R).map f) +
        (actualNativeKbInstalledShiftFunctor31 R r).map ((chainToKb R).map g) := by
  letI := actualNativeKbPreadditive31 R
  let Q := chainToKb R
  let V : Kbounded R ⥤ Kbounded R := actualNativeKbInstalledShiftFunctor31 R r
  let S : BoundedCoh R ⥤ BoundedCoh R := nativeShiftBoundedFunctor31 R r
  have hf : V.map (Q.map f) = Q.map (S.map f) :=
    actualNativeKbIntegralShift_map_chain31 r f
  have hg : V.map (Q.map g) = Q.map (S.map g) :=
    actualNativeKbIntegralShift_map_chain31 r g
  calc
    _ = V.map (Q.map (actualNativeBoundedChainAdd31 f g)) :=
      congrArg (fun a : Q.obj A ⟶ Q.obj B => V.map a)
        (actualNativeKbRHomGroup_rep_add31 f g)
    _ = Q.map (actualNativeBoundedChainAdd31 (S.map f) (S.map g)) :=
      actualNativeKbInstalledShiftRepAdd31 r f g
    _ = Q.map (S.map f) + Q.map (S.map g) :=
      (actualNativeKbRHomGroup_rep_add31 (S.map f) (S.map g)).symm
    _ = _ :=
      congrArg₂ (fun a b : Q.obj (S.obj A) ⟶ Q.obj (S.obj B) => a + b) hf.symm hg.symm

theorem actualNativeKbInstalledShiftFunctor_additive31 (R : Type u) [CommRing R] (r : ℤ) :
    letI := actualNativeKbPreadditive31 R
    (actualNativeKbInstalledShiftFunctor31 R r).Additive := by
  letI := actualNativeKbPreadditive31 R
  refine { map_add := ?_ }
  intro X Y a b
  obtain ⟨A₀⟩ := X
  obtain ⟨B₀⟩ := Y
  obtain ⟨f,rfl⟩ := (chainToKb R).map_surjective a
  obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective b
  exact actualNativeKbInstalledShift_map_addRep31 (A:=A₀) (B:=B₀) r f g

theorem actualNativeKbShiftFunctor_all_additive31 (R : Type u) [CommRing R] :
    letI := actualNativeKbHasShift31 R
    letI := actualNativeKbPreadditive31 R
    ∀ r : ℤ, (shiftFunctor (Kbounded R) r).Additive :=
  fun r => actualNativeKbInstalledShiftFunctor_additive31 R r

#print axioms actualNativeKbInstalledShift_map_addRep31
#print axioms actualNativeKbInstalledShiftFunctor_additive31
#print axioms actualNativeKbShiftFunctor_all_additive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
