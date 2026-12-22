import HigherReconstruction.DiagonalBRTVPrintedLiteralDGRoute31
import HigherReconstruction.DiagonalBRTVActualSYBRTVInverseCokerLaw31

/-! A genuine BRTV ψ may be expressed in its printed commutator
coordinates. Move only the MF endpoint through the actual literal
rephasing route. Its ordinary cokernel is the same degree-zero
functor through that coordinate change. Keep the stated actual
ψ from the exact source, rather than promoting an ordinary functor
to a dg equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

abbrev actualSYBRTVPrintedPhaseRoute31 (F : P k I) :=
  Z2.brtvLiteralToPrintedRoute31 (algebraMap k (P k I)) F

abbrev actualSYBRTVPrintedInverseRoute31 (F : P k I) (R : Type u) [CommRing R] [Algebra k R] :=
  Route (actualSYReferenceSingularity31 k (R:=R)).model
    (Z2.brtvPrintedLiteralCategory31 (algebraMap k (P k I)) F)

abbrev actualSYBRTVPrintedCokerFunctor31 :=
  (actualSYBRTVPrintedPhaseRoute31 k F).originalHZeroEquiv31.inverse ⋙
    actualSYReferenceLiteralCokerFunctor31 k s a

def actualSYBRTVPrintedCoker_read31 :
    (actualSYBRTVPrintedPhaseRoute31 k F).originalHZeroEquiv31.functor ⋙
      actualSYBRTVPrintedCokerFunctor31 k s a ≅ actualSYReferenceLiteralCokerFunctor31 k s a := by
  let E := (actualSYBRTVPrintedPhaseRoute31 k F).originalHZeroEquiv31
  let C := actualSYReferenceLiteralCokerFunctor31 k s a
  exact (Functor.associator E.functor E.inverse C).symm ≪≫
    Functor.isoWhiskerRight E.unitIso.symm C ≪≫ Functor.leftUnitor C

def actualSYBRTVLiteralRouteFromPrinted31 (ψ : actualSYBRTVPrintedInverseRoute31 k F R) :
    actualSYBRTVInverseDGRoute31 k F R :=
  ψ.trans (actualSYBRTVPrintedPhaseRoute31 k F).symm

def actualSYBRTVLiteralInverseLawFromPrinted31
    (ψ : actualSYBRTVPrintedInverseRoute31 k F R)
    (h : actualSYBRTVPrintedCokerFunctor31 k s a ⋙ ψ.originalHZeroEquiv31.functor ≅
      𝟭 (Table.OriginalHZeroObj31 (Z2.brtvPrintedLiteralCategory31 (algebraMap k (P k I)) F).dg)) :
    actualSYBRTVInverseCokerLaw31 k s a (actualSYBRTVLiteralRouteFromPrinted31 k ψ) := by
  let E := (actualSYBRTVPrintedPhaseRoute31 k F).originalHZeroEquiv31
  let H := ψ.originalHZeroEquiv31.functor
  let C := actualSYReferenceLiteralCokerFunctor31 k s a
  let C' := actualSYBRTVPrintedCokerFunctor31 k s a
  change C ⋙ (H ⋙ E.inverse) ≅ 𝟭 _
  exact Functor.isoWhiskerRight (actualSYBRTVPrintedCoker_read31 k s a).symm (H ⋙ E.inverse) ≪≫
    Functor.associator E.functor C' (H ⋙ E.inverse) ≪≫
    Functor.isoWhiskerLeft E.functor
      ((Functor.associator C' H E.inverse).symm ≪≫
        Functor.isoWhiskerRight h E.inverse ≪≫ Functor.leftUnitor E.inverse) ≪≫
    E.unitIso.symm

theorem actualSYBRTVCokerEquivFromPrintedRoute31
    (ψ : actualSYBRTVPrintedInverseRoute31 k F R)
    (h : actualSYBRTVPrintedCokerFunctor31 k s a ⋙ ψ.originalHZeroEquiv31.functor ≅
      𝟭 (Table.OriginalHZeroObj31 (Z2.brtvPrintedLiteralCategory31 (algebraMap k (P k I)) F).dg)) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYBRTVCokerEquivFromInverseLaw31 k s a (actualSYBRTVLiteralRouteFromPrinted31 k ψ)
    (actualSYBRTVLiteralInverseLawFromPrinted31 k s a ψ h)

#print axioms actualSYBRTVPrintedCoker_read31
#print axioms actualSYBRTVLiteralRouteFromPrinted31
#print axioms actualSYBRTVLiteralInverseLawFromPrinted31
#print axioms actualSYBRTVCokerEquivFromPrintedRoute31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
