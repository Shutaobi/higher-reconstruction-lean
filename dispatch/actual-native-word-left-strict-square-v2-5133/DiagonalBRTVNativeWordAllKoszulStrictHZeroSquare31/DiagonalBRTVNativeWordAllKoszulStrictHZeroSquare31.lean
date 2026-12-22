import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulStrict31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroIngress31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroLadders31

/-! The actual R zero-word inclusion and strict restriction along π
give the same H⁰ square by their graded-map equation. Fix both label
maps and both real final tables before elaborating that equation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable strictConeHZeroSquareIso31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

theorem nativeWordAllKoszulZeroStrict_square31 (A B : BoundedCoh R) (n : ℤ)
    (x : (nativeBoundedZeroCochain31 k (nativePerfectK31 R) A B).X n) :
    ((nativeWordAllKoszulStrict31 s Q).map A B).app n
      (((nativeBoundedZeroIngress31 k (nativePerfectK31 R)).map A B).app n x) =
    (Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).app n
      (((nativeKoszulRestrictionZeroStrict31 s (nativePerfectK31 R)).map A B).app n x) := by
  rcases x with ⟨z⟩
  change ((nativeWordAllKoszulStrict31 s Q).map A B).app n (zeroWord k (nativePerfectK31 R) z) =
    (Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).app n
      (((nativeKoszulRestrictionZeroStrict31 s (nativePerfectK31 R)).map A B).app n (ULift.up z))
  exact nativeWordAllKoszulStrict_zero31 s Q n z

def nativeWordAllKoszulZeroStrictHZeroSquare31 :=
  strictConeHZeroSquareIso31
    (L:=nativeBoundedZeroTable31 k (nativePerfectK31 R))
    (M:=nativeWordTable31 k (nativePerfectK31 R))
    (P:=liftTable (actualKoszulCohsTable31 F)) (T:=Q.dg)
    (f:=nativeKoszulObj31 s) (g:=id)
    (A:=nativeBoundedZeroIngress31 k (nativePerfectK31 R))
    (B:=nativeWordAllKoszulStrict31 s Q)
    (C:=nativeKoszulRestrictionZeroStrict31 s (nativePerfectK31 R)) (D:=Q.ingress)
    (h:=nativeWordAllKoszulZeroStrict_square31 s Q)

#print axioms nativeWordAllKoszulZeroStrict_square31
#print axioms nativeWordAllKoszulZeroStrictHZeroSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
