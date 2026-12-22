import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulOrdinaryArrow31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngressMapValue31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31
import HigherReconstruction.DiagonalBRTVTableHomLiftStrictHZero31

/-! The actual left strict dg leg has its exact ordinary ingress
square on every native R chain arrow, not just on object labels.
Both sides use the same closed values already compared all-degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open DiagonalClasses (onH onH_cls cls)
open TableHomLift31 (strictConeFunctorHZero31 liftHZeroEquiv31 liftHZeroEquiv31_cls)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

private abbrev nativeWordAllKoszulHZero31 :=
  nativeWordStandardHZeroFunctor31 k Kᵣ ⋙ strictConeFunctorHZero31 (nativeWordAllKoszulStrict31 s Q)

theorem nativeWordAllKoszulOrdinary_map_fac31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (wordHZeroChainFunctor31 k Kᵣ ⋙ nativeWordAllKoszulHZero31 s Q).map f =
      (nativeKoszulFunctor31 s ⋙ nativeAllKoszulOrdinaryIngress31 s Q).map f := by
  let z := wordZeroCycle31 k Kᵣ (nativeCycles A B f).val (nativeCycles A B f).property
  let A' := nativeKoszulObj31 s A
  let B' := nativeKoszulObj31 s B
  let g : A' ⟶ B' := nativeKoszulHom31 s f
  let y := nativeAllKoszulSourceStrictCycle31 g
  change onH ((nativeWordAllKoszulStrict31 s Q).map A B) 0
      (nativeWordStandardHZeroEquiv31 k Kᵣ A B (wordHZeroClass31 k Kᵣ A B z)) =
        (nativeAllKoszulOrdinaryIngress31 s Q).map g
  rw [nativeWordStandardHZeroEquiv31_class,nativeAllKoszulOrdinaryIngress_read31]
  change onH ((nativeWordAllKoszulStrict31 s Q).map A B) 0
      (cls ((nativeWordTable31 k Kᵣ).hom A B) 0 z) =
    onH (Q.ingress.map A' B') 0
      (liftHZeroEquiv31 (actualKoszulCohsTable31 F) A' B' (Table.degreeZero y))
  simp only [Table.degreeZero,liftHZeroEquiv31_cls,onH_cls]
  exact congrArg (cls (Q.dg.hom A' B') 0) (Subtype.ext (nativeWordAllKoszulStrict_ordinary31 s Q f))

theorem nativeWordAllKoszulOrdinary_functor_fac31 :
    wordHZeroChainFunctor31 k Kᵣ ⋙ nativeWordAllKoszulHZero31 s Q =
      nativeKoszulFunctor31 s ⋙ nativeAllKoszulOrdinaryIngress31 s Q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  first
  | exact nativeWordAllKoszulOrdinary_map_fac31 s Q f
  | simpa using nativeWordAllKoszulOrdinary_map_fac31 s Q f

#print axioms nativeWordAllKoszulOrdinary_map_fac31
#print axioms nativeWordAllKoszulOrdinary_functor_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
