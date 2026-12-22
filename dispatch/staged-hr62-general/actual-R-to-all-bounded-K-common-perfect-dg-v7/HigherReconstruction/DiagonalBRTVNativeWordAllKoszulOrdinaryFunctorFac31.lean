import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulOrdinaryArrow31
import HigherReconstruction.DiagonalBRTVNativeWordOrdinaryStrictHZeroBox31

/-! Compare the two real left H⁰ functors by typed boxed map values.
The generic factory records already proved the exact equality to
each original categorical composition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open DiagonalClasses (onH onH_cls cls)
open TableHomLift31
  (strictConeFunctorHZero31 liftHZeroEquiv31 liftHZeroEquiv31_cls BoxedHZeroMaps31
    strictClosedLiftHZeroPrecompBox31 strictClosedLiftHZeroPrecompBox_eq31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

private abbrev allKoszulLeftSourceBox31 : BoxedHZeroMaps31 Q.dg (nativeKoszulObj31 s) :=
  wordOrdinaryStrictHZeroBox31 k Kᵣ (nativeWordAllKoszulStrict31 s Q)

private abbrev allKoszulLeftTargetBox31 : BoxedHZeroMaps31 Q.dg (nativeKoszulObj31 s) :=
  strictClosedLiftHZeroPrecompBox31 (L:=actualKoszulCohsTable31 F)
    Q.ingress id (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g) (nativeKoszulFunctor31 s)

theorem nativeWordAllKoszulOrdinary_boxedValue31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (allKoszulLeftSourceBox31 s Q).map f = (allKoszulLeftTargetBox31 s Q).map f := by
  let z := wordZeroCycle31 k Kᵣ (nativeCycles A B f).val (nativeCycles A B f).property
  let A' := nativeKoszulObj31 s A
  let B' := nativeKoszulObj31 s B
  let y := nativeAllKoszulSourceStrictCycle31 (nativeKoszulHom31 s f)
  change onH ((nativeWordAllKoszulStrict31 s Q).map A B) 0
      (cls ((nativeWordTable31 k Kᵣ).hom A B) 0 z) =
    onH (Q.ingress.map A' B') 0
      (liftHZeroEquiv31 (actualKoszulCohsTable31 F) A' B' (Table.degreeZero y))
  simp only [Table.degreeZero,liftHZeroEquiv31_cls,onH_cls]
  exact congrArg (cls (Q.dg.hom A' B') 0) (Subtype.ext (nativeWordAllKoszulStrict_ordinary31 s Q f))

theorem nativeWordAllKoszulOrdinary_functor_fac31 :
    wordHZeroChainFunctor31 k Kᵣ ⋙ (nativeWordStandardHZeroFunctor31 k Kᵣ ⋙
        strictConeFunctorHZero31 (nativeWordAllKoszulStrict31 s Q)) =
      nativeKoszulFunctor31 s ⋙ nativeAllKoszulOrdinaryIngress31 s Q :=
  (wordOrdinaryStrictHZeroBox_eq31 k Kᵣ (nativeWordAllKoszulStrict31 s Q)).symm.trans
    ((BoxedHZeroMaps31.toFunctor_congr (allKoszulLeftSourceBox31 s Q) (allKoszulLeftTargetBox31 s Q)
      (fun {_ _} f => nativeWordAllKoszulOrdinary_boxedValue31 s Q f)).trans
        (strictClosedLiftHZeroPrecompBox_eq31 (L:=actualKoszulCohsTable31 F)
          Q.ingress id (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
          (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g) (nativeKoszulFunctor31 s)))

#print axioms nativeWordAllKoszulOrdinary_boxedValue31
#print axioms nativeWordAllKoszulOrdinary_functor_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
