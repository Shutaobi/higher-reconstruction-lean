import HigherReconstruction.DiagonalBRTVConstructedProjectiveInverseCokerLaw21
import HigherReconstruction.DiagonalBRTVFrozenPrintedLiteralEntryEndsOfSupportedPublished31

/-! First same-field caller of the original unmarked point extraction,
for use over the complex ground field. The fixed printed comparisons
are constructed on both sides from their original quartet Coker
routes. The supplied Perf equivalence need not carry the residue
object to the other residue object. This is not a field descent law. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual PointRecovery.Morita.Table.Walk
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch Characteristic.Upper
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v w
variable {k I I' : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable (A : Split k I D) (B : Split k I' D')
variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]

theorem actualPrintedPrimitiveEnds_of_sameFieldPerf21
    (e : R₀ ≃ₐ[k] Hyp A.potential) (e' : R₁ ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation A e))
    (M : Fibre.ConstructedProjectiveQuartetInputs31 (Source.presentation B e'))
    (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R₀)).supported
      (actualSYReferenceSingularity31 k (R:=R₁)).supported) :
    Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B) := by
  let a := Source.regular_fibre A nz
  let b := Source.regular_fibre B nz'
  have hL : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence := L.cokerIsEquivalence21 a
  have hM : (canonicalSigmaPrintedFunctor31 e' nz').IsEquivalence := M.cokerIsEquivalence21 b
  let q := canonicalSigmaPrintedOnPerfectOfReferenceBRTV31 e e' nz nz'
    hL hM (L.syRoute21 a) (M.syRoute21 b) (L.inverseCokerLaw21 a) (M.inverseCokerLaw21 b) p
  exact frozenPrintedLiteralEntryEndsOfSupportedPublished31 A B Js Jl Ks Kl Ka Kd
    (canonicalSigmaPrintedLiteralComparisonAtPoint31 e nz hL)
    (canonicalSigmaPrintedLiteralComparisonAtPoint31 e' nz' hM) q

#print axioms actualPrintedPrimitiveEnds_of_sameFieldPerf21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
