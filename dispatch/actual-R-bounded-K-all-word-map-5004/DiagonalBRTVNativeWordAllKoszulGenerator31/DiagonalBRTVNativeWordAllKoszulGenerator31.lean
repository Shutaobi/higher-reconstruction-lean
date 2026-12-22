import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectLabel31
import HigherReconstruction.DiagonalBRTVNativeKoszulRawStrictRestriction31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalDiff31

/-! The actual word generators of the R dg quotient map to the
same K(P,F) restriction and the specified same-label contractions
in the named all-bounded K quotient. The laws are the actual strict
π restriction followed by the strict quotient ingress. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
local notation "Kᵣ" => nativePerfectK31 R
set_option maxRecDepth 4700

def nativeWordAllKoszulGenerator31 :
    WordTargetGen31 k Kᵣ Q.dg (nativeKoszulObj31 s) where
  onZero A B q := ((Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).app q).comp
    (((nativeKoszulRestrictionZeroStrict31 s Kᵣ).map A B).app q)
  eps A hA := Q.epsilon (nativeKoszulObj31 s A)
    (nativeAllKoszulPerfectLabel_of_restriction31 s A hA)

theorem nativeWordAllKoszulGenerator_d31 :
    WordTargetZeroComm31 k Kᵣ (nativeWordAllKoszulGenerator31 s Q) := by
  intro A B q f
  let J := Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)
  let V := (nativeKoszulRestrictionZeroStrict31 s Kᵣ).map A B
  exact (J.comm q (V.app q (ULift.up f))).trans
    (congrArg (J.app (q+1)) (V.comm q (ULift.up f)))

theorem nativeWordAllKoszulGenerator_id31 :
    WordTargetIdLaw31 k Kᵣ (nativeWordAllKoszulGenerator31 s Q) := by
  intro A
  let J := Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s A)
  exact (congrArg (J.app 0) ((nativeKoszulRestrictionZeroStrict31 s Kᵣ).unit A)).trans
    (Q.ingress.unit (nativeKoszulObj31 s A))

theorem nativeWordAllKoszulGenerator_mul31 :
    WordTargetZeroMul31 k Kᵣ (nativeWordAllKoszulGenerator31 s Q) := by
  intro A B C p q n e g f
  let V := nativeKoszulRestrictionZeroStrict31 s Kᵣ
  let A' := nativeKoszulObj31 s A
  let B' := nativeKoszulObj31 s B
  let C' := nativeKoszulObj31 s C
  let x := (V.map B C).app q (ULift.up g)
  let y := (V.map A B).app p (ULift.up f)
  have h := V.comp (a:=A) (b:=B) (c:=C) e (ULift.up g) (ULift.up f)
  change (V.map A C).app n (nativeZeroMul31 k Kᵣ e (ULift.up g) (ULift.up f)) =
    _ at h
  rw [nativeZeroMul_read31] at h
  exact (congrArg ((Q.ingress.map A' C').app n) h).trans
    (Q.ingress.comp (a:=A') (b:=B') (c:=C') e x y)

theorem nativeWordAllKoszulGenerator_eps31 :
    WordTargetEpsDiff31 k Kᵣ (nativeWordAllKoszulGenerator31 s Q) := by
  intro A hA
  exact Q.d_epsilon (nativeKoszulObj31 s A)
    (nativeAllKoszulPerfectLabel_of_restriction31 s A hA)

#print axioms nativeWordAllKoszulGenerator31
#print axioms nativeWordAllKoszulGenerator_d31
#print axioms nativeWordAllKoszulGenerator_id31
#print axioms nativeWordAllKoszulGenerator_mul31
#print axioms nativeWordAllKoszulGenerator_eps31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
