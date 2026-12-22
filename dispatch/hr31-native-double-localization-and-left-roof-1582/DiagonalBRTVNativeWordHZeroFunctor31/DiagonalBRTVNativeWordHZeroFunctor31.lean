import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZeroCategory31

/-! Bounded chain maps into the verified word H⁰ category, on all objects.
The map is the original zero-length representative, not the stalk-only
ordinary module functor and not a putative equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

def wordHZeroChain31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (⟨A⟩ : WordHZeroObj31 k K) ⟶ (⟨B⟩ : WordHZeroObj31 k K) :=
  wordHZeroClass31 k K A B
    (wordZeroCycle31 k K (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property)

theorem wordHZeroChain_comp31 {A B C : BoundedCoh R} (f : A ⟶ B) (g : B ⟶ C) :
    wordHZeroChain31 k K (f ≫ g) = wordHZeroChain31 k K f ≫ wordHZeroChain31 k K g := by
  change wordHZeroChain31 k K (f ≫ g) =
    wordHZeroComp31 k K A B C (wordHZeroChain31 k K g) (wordHZeroChain31 k K f)
  symm
  unfold wordHZeroChain31
  rw [wordHZeroComp31_class]
  apply congrArg (wordHZeroClass31 k K A C)
  apply Subtype.ext
  exact (wordComp0_31_zeroWord k K (ofChain (A:=B) (B:=C) g).val
    (ofChain (A:=A) (B:=B) f).val).trans
      (congrArg (zeroWord k K) (ofChain_comp (A:=A) (B:=B) (C:=C) g f)).symm

def wordHZeroChainFunctor31 : BoundedCoh R ⥤ WordHZeroObj31 k K where
  obj A := ⟨A⟩
  map f := wordHZeroChain31 k K f
  map_id _ := rfl
  map_comp f g := wordHZeroChain_comp31 k K f g

section Selected
open SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedArrow)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}

theorem wordHZeroChain_selected31 (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (hb : Splits F b) :
    (wordHZeroChainFunctor31 k K).map (selectedArrow s h hb) = selectedWordHZero31 k K s h hb :=
  rfl
end Selected

#print axioms wordHZeroChain_comp31
#print axioms wordHZeroChainFunctor31
#print axioms wordHZeroChain_selected31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
