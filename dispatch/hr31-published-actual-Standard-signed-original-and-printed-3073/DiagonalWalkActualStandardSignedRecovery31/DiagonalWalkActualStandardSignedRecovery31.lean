import HigherReconstruction.DiagonalWalkActualStandardFromPublished31
import HigherReconstruction.DiagonalSignedRecovery

/-! Consume the actual same-model Hochschild Standard at the existing
unmarked recovery endpoint. The original U, V and perfect-module route
are retained; this theorem does not supply them. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BRTV
open PointRecovery.Morita.Table.Walk
universe u w w'
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type u} {J : Type w} {J' : Type w'}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] (A : Split k I J) (B : Split k I' J')
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
  {S : Singularity k R₀} {T : Singularity k R₁}
variable (Js : ∀ C : Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Jl : ∀ C : Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)

include Js Jl Ks Kl Ka Kd in
theorem recover_signed_fromPublished31
    (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (U : Singularity.Comparison A e S) (V : Singularity.Comparison B e' T)
    (p : OnPerfect S.supported T.supported) :
    A.normalized.Recovered B.normalized :=
  A.recover_signed B s nz nz' U V
    (actualWalkStandardFromPublished31.{u,u} Js Jl Ks Kl Ka Kd) p

#print axioms recover_signed_fromPublished31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
