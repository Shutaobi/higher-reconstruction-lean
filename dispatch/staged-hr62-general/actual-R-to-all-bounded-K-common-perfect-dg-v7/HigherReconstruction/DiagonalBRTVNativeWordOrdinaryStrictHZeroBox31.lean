import HigherReconstruction.DiagonalBRTVOrdinaryBoxedHZeroMaps31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! Box the literal native Word closed-class ingress followed by
an arbitrary genuine strict dg map; equality with the original
ordinary composition is proved at this generic interface. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
open DiagonalClasses (onH cls)
open TableHomLift31 (BoxedHZeroMaps31 strictConeFunctorHZero31)
universe u w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {T : Type w}
variable {M : Table.{u,u+1,w} k T} {o : BoundedCoh R → T}
variable (G : Table.StrictConeFunctor31 (nativeWordTable31 k K) M o)

def wordOrdinaryStrictHZeroBox31 : BoxedHZeroMaps31 M o where
  map {A B} f := onH (G.map A B) 0 (cls ((nativeWordTable31 k K).hom A B) 0
    (wordZeroCycle31 k K (nativeCycles A B f).val (nativeCycles A B f).property))
  one A := (wordHZeroChainFunctor31 k K ⋙
    (nativeWordStandardHZeroFunctor31 k K ⋙ strictConeFunctorHZero31 G)).map_id A
  mul f g := (wordHZeroChainFunctor31 k K ⋙
    (nativeWordStandardHZeroFunctor31 k K ⋙ strictConeFunctorHZero31 G)).map_comp f g

theorem wordOrdinaryStrictHZeroBox_eq31 :
    (wordOrdinaryStrictHZeroBox31 k K G).toFunctor =
      wordHZeroChainFunctor31 k K ⋙
        (nativeWordStandardHZeroFunctor31 k K ⋙ strictConeFunctorHZero31 G) := rfl

#print axioms wordOrdinaryStrictHZeroBox31
#print axioms wordOrdinaryStrictHZeroBox_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
