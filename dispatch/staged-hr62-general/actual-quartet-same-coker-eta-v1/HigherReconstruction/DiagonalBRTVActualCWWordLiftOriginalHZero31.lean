import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYLiftArrow31
import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZero31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31

/-! The physical 3657 CW dg arrow on arbitrary original H⁰
word classes. Its H⁰ map is the real evaluator followed by
Hom-up, on the same word and the same native CW73 witness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient FormalDiagonalHessian PointRecovery.Morita TableHomLift31
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
open DiagonalClasses (onH)
universe u
variable (k : Type u) [Field k] {R I : Type u} [CommRing R] [Algebra k R]
variable [IsLocalRing R] [Fintype I] {F : P k I} (s : Fibre k R F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R
local notation "CW" => actualCW73FirstDerivedHomInvariant31 k (R:=R)
local notation "S" => actualSYTable31 k (R:=R)

abbrev actualCWWordOriginalHZeroLifted31 :=
  (nativeWordCWQuasiEquiv31 k s hCW).originalHZeroEquiv31.functor

theorem actualCWWordLiftOriginalHZero_map31 {A B : WordHZeroObj31 k Kᵣ} (f : A ⟶ B) :
    (nativeWordStandardHZeroFunctor31 k Kᵣ ⋙ actualCWWordOriginalHZeroLifted31 k s hCW).map f =
      (actualSYWordHZeroFunctor31 k CW ⋙ liftOriginalHZeroFunctor31 S).map f := by
  let x := nativeWordStandardHZeroEquiv31 k Kᵣ A.model B.model f
  change onH ((actualSYWordLiftStrict31 k CW).map A.model B.model) 0 x =
    liftHGradeEquiv31 ((S).hom A.model B.model) 0 (actualSYWordOnH31 k CW A.model B.model 0 x)
  exact actualSYWordLift_onH31 k CW A.model B.model 0 x

def actualCWWordLiftOriginalHZeroIso31 :
    nativeWordStandardHZeroFunctor31 k Kᵣ ⋙ actualCWWordOriginalHZeroLifted31 k s hCW ≅
      actualSYWordHZeroFunctor31 k CW ⋙ liftOriginalHZeroFunctor31 S :=
  NatIso.ofComponents (fun A => Iso.refl (⟨A.model⟩ : Table.OriginalHZeroObj31 (liftTable S))) (by
    intro A B f
    let X := nativeWordStandardHZeroFunctor31 k Kᵣ ⋙ actualCWWordOriginalHZeroLifted31 k s hCW
    let Y := actualSYWordHZeroFunctor31 k CW ⋙ liftOriginalHZeroFunctor31 S
    have hx : X.map f ≫ 𝟙 (X.obj B) = X.map f := CategoryTheory.Category.comp_id _
    have hy : 𝟙 (Y.obj A) ≫ Y.map f = Y.map f := CategoryTheory.Category.id_comp _
    exact hx.trans ((actualCWWordLiftOriginalHZero_map31 k s hCW f).trans hy.symm))

#print axioms actualCWWordLiftOriginalHZero_map31
#print axioms actualCWWordLiftOriginalHZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
