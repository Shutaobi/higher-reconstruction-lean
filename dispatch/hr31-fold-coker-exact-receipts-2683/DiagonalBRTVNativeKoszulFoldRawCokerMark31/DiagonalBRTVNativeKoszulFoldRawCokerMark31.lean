import HigherReconstruction.DiagonalBRTVFiniteMFFramedCoker31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldRawHZero31

/-! On the same actual Raw S, the frame label is identified with the
direct ordinary Fold cokernel by genuine mutually inverse maps. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (Q : KoszulBounded31 A.normalized.potential)
variable (hQ : ∀ i, Module.Projective (P k I) (Q.base.cochain.X i))

def foldOriginalDirectCokMark31 : U.singular.model.Obj :=
  U.singular.coh.atModule
    ((Source.presentation A e).finiteMFCokR31 (foldTotalFiniteMF31 Q hQ))

theorem foldOriginalMark_directCok31 :
    Nonempty (U.singular.model.dg.Match (foldOriginalMark31 U Q hQ)
      (foldOriginalDirectCokMark31 U Q hQ)) :=
  U.singular.coh.matching ((Source.presentation A e).framedPowerSeriesCokR31 (foldTotalFiniteMF31 Q hQ))

#print axioms foldOriginalDirectCokMark31
#print axioms foldOriginalMark_directCok31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
