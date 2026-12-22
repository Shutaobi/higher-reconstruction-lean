import HigherReconstruction.DiagonalBRTVLiteralOtherSliceSameCokerExtends21
import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21

/-! Supply scalar extension across the same original j' from independent
MCM membership of its actual cokernel S' (or its zero case). The ordinary
entry realization uses this Fibre and this S'. Its factor is shifted once
as a reference label; the literal double-shift Coker is identified over R
before applying the already-constructed transport. This neither selects a
new top row nor identifies S' with the fixed input Q's signed Coker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOtherSlice_extendsScalar_ofIndependentDepth21
    (aAff : Affine F) (J' S' : Coh R) [Module.Projective R J'.M]
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (d : ℕ) (hcard : Fintype.card I = d+1)
    (hS : Subsingleton S'.M ∨ Depth.AtLeast R S'.M d) :
    top.Extends R := by
  obtain ⟨presentation⟩ : Nonempty
      (_root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.AmbientPresentationOfCoh31 s S') := by
    rcases hS with hz | hDepth
    · exact _root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ambientPresentationOfZero31 s S' hz
    · exact _root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ambientPresentationOfDepth31
        s aAff d hcard S' hDepth
  obtain ⟨M,⟨e⟩⟩ :=
    _root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.actualEntryCokOfAmbientPresentation31
      s S' presentation
  let L : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 M.down)
  have eSigned : (s.entryCok (Factor.literalSuspendFactor31 L.down)).M ≃ₗ[R] S'.M :=
    (literalDoubleSuspendCokerR21 s M.down).trans e
  exact literalOtherSlice_extendsScalar_ofSameSignedCoker21 s Q aAff J' S' top L eSigned

#print axioms literalOtherSlice_extendsScalar_ofIndependentDepth21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
