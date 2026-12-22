import HigherReconstruction.DiagonalBRTVNativeLiteralPositiveCosyzygy31
import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! A genuine positive cosyzygy in the original second quotient for an
already given actual MCM coherent module (or the zero module). The
original affine fibre supplies its ambient length-one presentation.
The output is the entry cokernel of the same factorization or its true
signed suspension. The base depth and input MCM condition are explicit;
no essential-surjectivity assertion is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
open FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

include s in
theorem actualNativeMCMPositiveShiftCosyzygy31 (a : Affine F) (d : ℕ)
    (hcard : Fintype.card I = d+1) (hBase : Depth.AtLeast R R d)
    (M : Coh R) (hM : Subsingleton M.M ∨ Depth.AtLeast R M.M d) (n : ℕ) :
    ∃ N : Coh R, (Subsingleton N.M ∨ Depth.AtLeast R N.M d) ∧
      Nonempty ((qPerf31 R).obj ((qAc R).obj (nativeShift31 (object M) (n : ℤ))) ≅
        (qPerf31 R).obj ((qAc R).obj (object N))) := by
  obtain ⟨T⟩ : Nonempty
      (_root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.AmbientPresentationOfCoh31 s M) := by
    rcases hM with h0 | hdepth
    · exact _root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ambientPresentationOfZero31 s M h0
    · exact _root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ambientPresentationOfDepth31 s a d hcard M hdepth
  obtain ⟨Q,⟨e⟩⟩ :=
    _root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.actualEntryCokOfAmbientPresentation31 s M T
  let W := actualNativeLiteralPositiveCosyzygyFactor31 Q.down (actualLiteralConnectingParityAt31 false n)
  let N := s.entryCok W
  have hN : Subsingleton N.M ∨ Depth.AtLeast R N.M d := s.literalEntryCokDepth31 a W d hBase
  let u := actualNativeStalkLinearEquivIso31 (M:=s.entryCok Q.down) (N:=M) e
  let v := (nativeShiftBoundedFunctor31 R (n : ℤ)).mapIso u
  let G : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  exact ⟨N,hN,⟨(G.mapIso v).symm ≪≫ actualNativeLiteralPositiveCosyzygyIso31 s Q.down a n⟩⟩

#print axioms actualNativeMCMPositiveShiftCosyzygy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
