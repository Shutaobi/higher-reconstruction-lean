import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulOrdinaryArrow31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroHZeroFunctor31
import HigherReconstruction.DiagonalBRTVStrictConeClosedIngressNaturality31

/-! Restriction along the fixed π sends the literal original R closed
representative to the same underlying strict K closed representative,
before passage to the common quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictConeRawClosedIngressIso31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

def nativeWordAllKoszulRawHZeroSquare31 :=
  strictConeRawClosedIngressIso31
    (L:=nativeBoundedZeroTable31 k (nativePerfectK31 R)) (M:=actualKoszulCohsTable31 F)
    (J:=nativeKoszulRestrictionZeroStrict31 s (nativePerfectK31 R))
    (D:=BoundedCoh R) (o:=id)
    (r:=fun {_ _} f => nativeBoundedZeroChainCycle31 k (nativePerfectK31 R) f)
    (p:=fun {_ _} f => nativeAllKoszulSourceStrictCycle31 (nativeKoszulHom31 s f))
    (r0:=fun _ => rfl)
    (r1:=fun {_ _ _} f g => nativeBoundedZeroChainCycle_comp31 k (nativePerfectK31 R) f g)
    (p0:=fun _ => rfl)
    (p1:=fun {A C B} f g => by
      have e := (nativeKoszulFunctor31 s).map_comp f g
      change nativeKoszulHom31 s (f ≫ g) = nativeKoszulHom31 s f ≫ nativeKoszulHom31 s g at e
      exact (congrArg (fun w : nativeKoszulObj31 s A ⟶ nativeKoszulObj31 s B =>
        nativeAllKoszulSourceStrictCycle31 w) e).trans
        (nativeAllKoszulSourceStrictCycle_comp31 (nativeKoszulHom31 s f) (nativeKoszulHom31 s g)))
    (h:=fun {_ _} f => ULift.ext _ _ (nativeAllKoszulRestrictionClosed_read31 s f))

#print axioms nativeWordAllKoszulRawHZeroSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
