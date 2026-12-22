import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedRecoverOfBRTVInverseLaw31
import HigherReconstruction.DiagonalBRTVActualSYBRTVPrintedInverseLaw31

/-! Express the genuine same-chart comparison in the published
commutator convention. Move its endpoint along the verified literal
phase change, then use the same already checked inverse-coker law.
The cross-chart dg Morita input is the unchanged unmarked comparison. -/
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
  (e : R₀ ≃ₐ[k] Hyp A.potential) (e' : R₁ ≃ₐ[k] Hyp B.potential)
  (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
variable (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
set_option maxRecDepth 4700

variable (ψ : actualSYBRTVPrintedInverseRoute31 k A.normalized.potential R₀)
  (ψ' : actualSYBRTVPrintedInverseRoute31 k B.normalized.potential R₁)
variable (hψ : actualSYBRTVPrintedCokerFunctor31 k (Source.presentation A e)
      (Source.regular_fibre A nz) ⋙ ψ.originalHZeroEquiv31.functor ≅
    𝟭 (Table.OriginalHZeroObj31
      (Z2.brtvPrintedLiteralCategory31 (algebraMap k (P k I)) A.normalized.potential).dg))
  (hψ' : actualSYBRTVPrintedCokerFunctor31 k (Source.presentation B e')
      (Source.regular_fibre B nz') ⋙ ψ'.originalHZeroEquiv31.functor ≅
    𝟭 (Table.OriginalHZeroObj31
      (Z2.brtvPrintedLiteralCategory31 (algebraMap k (P k I')) B.normalized.potential).dg))

include Js Jl Ks Kl Ka Kd ψ ψ' hψ hψ' in
theorem canonicalSigmaPrintedRecoverOfBRTVPrintedLaw31
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R₀)).supported
      (actualSYReferenceSingularity31 k (R:=R₁)).supported) :
    A.normalized.Recovered B.normalized := by
  let rL := actualSYBRTVLiteralRouteFromPrinted31 k ψ
  let rR := actualSYBRTVLiteralRouteFromPrinted31 k ψ'
  let hL : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e)
      (Source.regular_fibre A nz) rL :=
    actualSYBRTVLiteralInverseLawFromPrinted31 k (Source.presentation A e)
      (Source.regular_fibre A nz) ψ hψ
  let hR : actualSYBRTVInverseCokerLaw31 k (Source.presentation B e')
      (Source.regular_fibre B nz') rR :=
    actualSYBRTVLiteralInverseLawFromPrinted31 k (Source.presentation B e')
      (Source.regular_fibre B nz') ψ' hψ'
  exact canonicalSigmaPrintedRecoverOfBRTVInverseLaw31 A B e e' nz nz'
    Js Jl Ks Kl Ka Kd rL rR hL hR sq p

#print axioms canonicalSigmaPrintedRecoverOfBRTVPrintedLaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
