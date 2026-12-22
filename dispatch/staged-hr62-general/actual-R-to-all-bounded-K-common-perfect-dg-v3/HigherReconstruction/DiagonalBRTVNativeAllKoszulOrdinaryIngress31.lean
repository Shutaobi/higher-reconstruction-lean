import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirect31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsClosedZero31

/-! Ordinary strict bounded K maps enter the actual common quotient
with their literal closed representatives. This reads the same dg
ingress; it does not replace the graded functor or claim localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
open TableHomLift31 (strictClosedLiftHZeroDirect31 liftHZeroEquiv31)
open DiagonalClasses (onH)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
set_option maxRecDepth 4700

namespace KoszulBounded31

def nativeAllKoszulSourceStrictCycle31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (actualKoszulCohsTable31 F).ZMap A B 0 :=
  ⟨(actualKoszulCohsClosedZeroEquiv31 A B f).val,
    Subtype.ext (actualKoszulCohsClosedZeroEquiv31 A B f).property⟩

theorem nativeAllKoszulSourceStrictCycle_comp31 {A B C : KoszulBounded31 F}
    (f : A ⟶ B) (g : B ⟶ C) :
    nativeAllKoszulSourceStrictCycle31 (f ≫ g) =
      (actualKoszulCohsTable31 F).zcomp (zero_add (0:ℤ))
        (nativeAllKoszulSourceStrictCycle31 g) (nativeAllKoszulSourceStrictCycle31 f) := by
  apply Subtype.ext
  apply Subtype.ext
  change (nativeCycles A.base C.base (f ≫ g).val).val =
    (actualCohsTableComp31 (zero_add (0:ℤ))
      (nativeAllKoszulSourceStrictCycle31 g).val (nativeAllKoszulSourceStrictCycle31 f).val).val
  rw [actualCohsTableComp_read31,actualRegrade_self31]
  exact nativeCycles_comp g.val f.val

#print axioms nativeAllKoszulSourceStrictCycle31
#print axioms nativeAllKoszulSourceStrictCycle_comp31
end KoszulBounded31

namespace Fibre
variable (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)

def nativeAllKoszulOrdinaryIngress31 : KoszulBounded31 F ⥤ Table.OriginalHZeroObj31 Q.dg :=
  strictClosedLiftHZeroDirect31 (L:=actualKoszulCohsTable31 F) (M:=Q.dg)
    (C:=KoszulBounded31 F) Q.ingress id
      (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
      (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g)

theorem nativeAllKoszulOrdinaryIngress_read31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    (nativeAllKoszulOrdinaryIngress31 s Q).map f =
      onH (Q.ingress.map A B) 0 (liftHZeroEquiv31 (actualKoszulCohsTable31 F) A B
        (Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f))) := rfl

#print axioms nativeAllKoszulOrdinaryIngress31
#print axioms nativeAllKoszulOrdinaryIngress_read31
end Fibre
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
