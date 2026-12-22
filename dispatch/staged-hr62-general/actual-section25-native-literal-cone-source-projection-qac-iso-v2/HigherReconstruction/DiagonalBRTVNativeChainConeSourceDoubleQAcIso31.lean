import HigherReconstruction.DiagonalBRTVNativeChainConeSourceDoubleContract31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! The displayed retraction of the same literal Cone(w) gives an object
iso in the actual first localization, using its native homotopy equality.
Its hom is the original chain projector, not an inferred replacement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R]

def actualNativeChainConeSourceDoubleQAcIso31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (qAc R).obj (actualNativeChainConeSourceDouble31 f) ≅
      (qAc R).obj (nativeShift31 B 1) where
  hom := (qAc R).map (actualNativeChainConeSourceDoubleProject31 f)
  inv := (qAc R).map (actualNativeChainConeSourceDoubleSection31 f)
  hom_inv_id := by
    calc
      _ = (qAc R).map (actualNativeChainConeSourceDoubleProject31 f ≫
          actualNativeChainConeSourceDoubleSection31 f) :=
        (Functor.map_comp (qAc R) _ _).symm
      _ = (qAc R).map (𝟙 (actualNativeChainConeSourceDouble31 f)) :=
        (qAc_eq_of_nativeHomotopy (actualNativeChainConeSourceDouble_contract31 f)).symm
      _ = _ := CategoryTheory.Functor.map_id (qAc R) _
  inv_hom_id := by
    calc
      _ = (qAc R).map (actualNativeChainConeSourceDoubleSection31 f ≫
          actualNativeChainConeSourceDoubleProject31 f) :=
        (Functor.map_comp (qAc R) _ _).symm
      _ = (qAc R).map (𝟙 (nativeShift31 B 1)) :=
        congrArg (fun g : nativeShift31 B 1 ⟶ nativeShift31 B 1 => (qAc R).map g)
          (actualNativeChainConeSourceDoubleSection_project31 f)
      _ = _ := CategoryTheory.Functor.map_id (qAc R) _

theorem actualNativeChainConeSourceDoubleQAcIso_hom31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualNativeChainConeSourceDoubleQAcIso31 f).hom =
      (qAc R).map (actualNativeChainConeSourceDoubleProject31 f) := rfl

theorem actualNativeChainConeSourceDoubleQAcIso_inv31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualNativeChainConeSourceDoubleQAcIso31 f).inv =
      (qAc R).map (actualNativeChainConeSourceDoubleSection31 f) := rfl

#print axioms actualNativeChainConeSourceDoubleQAcIso31
#print axioms actualNativeChainConeSourceDoubleQAcIso_hom31
#print axioms actualNativeChainConeSourceDoubleQAcIso_inv31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
