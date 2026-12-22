import HigherReconstruction.DiagonalBRTVNativeRightFullSingletonHZero31
import HigherReconstruction.DiagonalBRTVNativeRightHullConeDisplay31

/-! If a literal pretr family is realized as the full right-module
subcategory, the realization needs no separate full-faithfulness axiom.
The singleton carrier and the actual two-term cone carrier are the
only coefficientwise readbacks used to obtain the W₂ display. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight NativeSizedDGRight31
universe u t
variable {k : Type u} [Field k] {S : Type (u+1)} {T : Type t}
variable {L : Table.{u,u+1,u+1} k S}
variable (real : T → ModuleR (singletonRightSource31 L)) (a : S → T)
variable (ea : ∀ A, real (a A) = singletonRightRep31 L A)
variable (cone : CategoryTheory.Arrow (OriginalHZeroObj31 (NativeRightLiteralTable31 real)) →
  OriginalHZeroObj31 (NativeRightLiteralTable31 real))

private def nativeRightObjectIso31 {C : Type*} [CategoryTheory.Category C] {X Y : C} (e : X = Y) : X ≅ Y := by
  subst Y
  exact Iso.refl X

theorem nativeRightFullSingletonConeDisplay31
    (eCone : ∀ {A B : S} (f : L.ZMap A B 0),
      real ((cone (CategoryTheory.Arrow.mk
        ((nativeRightFullSingletonHZero31 real a ea).map
          (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ from degreeZero f)))).val) = singletonRightCone31 f)
    {A B Z : S} (f : L.Hom A B 0) (hc : L.ConeOverClass31 f Z) :
    Nonempty ((nativeRightFullSingletonHZero31 real a ea).obj ⟨Z⟩ ≅
      cone (CategoryTheory.Arrow.mk ((nativeRightFullSingletonHZero31 real a ea).map
        (show (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ from f)))) := by
  let i := nativeRightFullSingletonHZero31 real a ea
  let rho := nativeRightFullHZeroIncl31 real
  let obj : ModuleR (singletonRightSource31 L) → NativeRightHZero31 L := fun M => ⟨M⟩
  have hs : LiteralHullRightSingletonRead31 i rho := by
    intro X
    exact ⟨nativeRightObjectIso31 (congrArg obj (ea X))⟩
  have ht : LiteralHullRightConeRead31 i cone rho := by
    intro X Y g
    exact ⟨nativeRightObjectIso31 (congrArg obj (eCone g))⟩
  exact nativeRightHullConeDisplay31 i cone rho hs ht f hc

#print axioms nativeRightFullSingletonConeDisplay31
end HigherReconstruction.PointRecovery.Morita.Table
end
