import HigherReconstruction.DiagonalBRTVNativeBoundedZeroHZeroFunctor31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroIngress31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! The original native degree-zero chain arrow enters the word
category in the same zero-length class through the raw dg table
as through the already constructed ordinary chain functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
open DiagonalClasses (onH onH_cls cls)
open TableHomLift31 (strictConeFunctorHZero31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
set_option maxRecDepth 4700

theorem nativeWordZeroIngressHZero_closed31 {A B : BoundedCoh R} (f : A ⟶ B) :
    onH ((nativeBoundedZeroIngress31 k K).map A B) 0
      (Table.degreeZero (nativeBoundedZeroChainCycle31 k K f)) =
    nativeWordStandardHZeroEquiv31 k K A B (wordHZeroChain31 k K f) := by
  let z := wordZeroCycle31 k K (nativeCycles A B f).val (nativeCycles A B f).property
  change onH ((nativeBoundedZeroIngress31 k K).map A B) 0
      (cls ((nativeBoundedZeroTable31 k K).hom A B) 0 (nativeBoundedZeroChainCycle31 k K f)) =
      nativeWordStandardHZeroEquiv31 k K A B (wordHZeroClass31 k K A B z)
  rw [onH_cls,nativeWordStandardHZeroEquiv31_class]
  exact congrArg (cls ((nativeWordTable31 k K).hom A B) 0) (Subtype.ext rfl)

def nativeWordZeroIngressHZeroFac31 :
    nativeBoundedZeroHZeroFromChain31 k K ⋙ strictConeFunctorHZero31 (nativeBoundedZeroIngress31 k K) ≅
      wordHZeroChainFunctor31 k K ⋙ nativeWordStandardHZeroFunctor31 k K :=
  NatIso.ofComponents (fun A => Iso.refl (⟨A⟩ : Table.OriginalHZeroObj31 (nativeWordTable31 k K))) (by
    intro A B f
    let S := nativeBoundedZeroHZeroFromChain31 k K ⋙ strictConeFunctorHZero31 (nativeBoundedZeroIngress31 k K)
    let T := wordHZeroChainFunctor31 k K ⋙ nativeWordStandardHZeroFunctor31 k K
    have he : S.map f = T.map f := nativeWordZeroIngressHZero_closed31 k K f
    have hs : S.map f ≫ 𝟙 (S.obj B) = S.map f := CategoryTheory.Category.comp_id _
    have ht : 𝟙 (T.obj A) ≫ T.map f = T.map f := CategoryTheory.Category.id_comp _
    exact hs.trans (he.trans ht.symm))

#print axioms nativeWordZeroIngressHZero_closed31
#print axioms nativeWordZeroIngressHZeroFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
