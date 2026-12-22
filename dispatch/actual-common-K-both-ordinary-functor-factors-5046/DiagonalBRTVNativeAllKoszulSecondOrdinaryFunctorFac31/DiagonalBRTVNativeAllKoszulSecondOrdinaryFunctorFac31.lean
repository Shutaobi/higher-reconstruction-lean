import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrictActualOrdinaryArrow31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngressMapValue31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31

/-! Exact ordinary map square for the already constructed Q₂ leg.
The projective source is the literal original strict category,
and the target map uses the same two ingresses on the same cycle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open DiagonalClasses (onH onH_cls cls)
open TableHomLift31 (strictConeFunctorHZero31 liftHZeroEquiv31 liftHZeroEquiv31_cls)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

private abbrev nativeAllKoszulSecondOrdinaryPre31 :=
  actualKoszulCohsStrictToHZero31 F ⋙ (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁ ⋙
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙
      strictConeFunctorHZero31 (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂)))

theorem nativeAllKoszulSecondOrdinary_map_fac31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f : A ⟶ B) :
    (nativeAllKoszulSecondOrdinaryPre31 s Q Q₁ Q₂).map f =
      (actualKoszulCohsStrictInclusion31 F ⋙ nativeAllKoszulOrdinaryIngress31 s Q).map f := by
  let g : A.val ⟶ B.val := f
  let x := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g
  let y := nativeAllKoszulSourceStrictCycle31 g
  change onH ((nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map A B) 0
      (onH (Q₂.ingress.map A B) 0 (onH (Q₁.ingress.map A B) 0
        (liftHZeroEquiv31 (actualKoszulFiniteProjectiveCohsTable31 F) A B (Table.degreeZero x)))) =
          (nativeAllKoszulOrdinaryIngress31 s Q).map g
  rw [nativeAllKoszulOrdinaryIngress_read31]
  change _ = onH (Q.ingress.map A.val B.val) 0
    (liftHZeroEquiv31 (actualKoszulCohsTable31 F) A.val B.val (Table.degreeZero y))
  simp only [Table.degreeZero,liftHZeroEquiv31_cls,onH_cls]
  exact congrArg (cls (Q.dg.hom A.val B.val) 0)
    (Subtype.ext (nativeAllKoszulSecondStrictActual_ordinary31 s Q Q₁ Q₂ f))

theorem nativeAllKoszulSecondOrdinary_functor_fac31 :
    nativeAllKoszulSecondOrdinaryPre31 s Q Q₁ Q₂ =
      actualKoszulCohsStrictInclusion31 F ⋙ nativeAllKoszulOrdinaryIngress31 s Q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  first
  | exact nativeAllKoszulSecondOrdinary_map_fac31 s Q Q₁ Q₂ f
  | simpa using nativeAllKoszulSecondOrdinary_map_fac31 s Q Q₁ Q₂ f

#print axioms nativeAllKoszulSecondOrdinary_map_fac31
#print axioms nativeAllKoszulSecondOrdinary_functor_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
