import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulGenerator31

/-! All finite-support native R words extend to the actual
all-bounded K perfect quotient, along π and its chosen contractions.
The distinguished ordinary and ε generators read literally. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
local notation "Kᵣ" => nativePerfectK31 R
local notation "G" => nativeWordAllKoszulGenerator31 s Q
set_option maxRecDepth 4700

def nativeWordAllKoszulStrict31 :
    Table.StrictConeFunctor31 (nativeWordTable31 k Kᵣ) Q.dg (nativeKoszulObj31 s) where
  map A B :=
    ⟨wordTargetEval31 k Kᵣ G A B, fun q z =>
      wordTargetEval_d31 k Kᵣ G (nativeWordAllKoszulGenerator_d31 s Q)
        (nativeWordAllKoszulGenerator_id31 s Q) (nativeWordAllKoszulGenerator_mul31 s Q)
        (nativeWordAllKoszulGenerator_eps31 s Q) q z⟩
  unit A := (wordTargetEval31_zeroWord k Kᵣ G A A 0 (idHom A)).trans
    (nativeWordAllKoszulGenerator_id31 s Q A)
  comp := by
    intro A B C p q n e g f
    exact wordTargetEval_m31 k Kᵣ G (nativeWordAllKoszulGenerator_mul31 s Q)
      (nativeWordAllKoszulGenerator_id31 s Q) e g f

theorem nativeWordAllKoszulStrict_zero31 {A B : BoundedCoh R} (q : ℤ)
    (f : Homogeneous A B q) :
    ((nativeWordAllKoszulStrict31 s Q).map A B).app q (zeroWord k Kᵣ f) =
      ((Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).app q)
        (((nativeKoszulRestrictionZeroStrict31 s Kᵣ).map A B).app q (ULift.up f)) :=
  wordTargetEval31_zeroWord k Kᵣ G A B q f

theorem nativeWordAllKoszulStrict_epsilon31 (A : BoundedCoh R) (hA : Kᵣ A) :
    ((nativeWordAllKoszulStrict31 s Q).map A A).app (-1) (epsilonWord31 k Kᵣ A hA) =
      Q.epsilon (nativeKoszulObj31 s A) (nativeAllKoszulPerfectLabel_of_restriction31 s A hA) :=
  wordTargetEval_epsilon_actual31 k Kᵣ G A hA (nativeWordAllKoszulGenerator_id31 s Q)

#print axioms nativeWordAllKoszulStrict31
#print axioms nativeWordAllKoszulStrict_zero31
#print axioms nativeWordAllKoszulStrict_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
