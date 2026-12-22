import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31
import HigherReconstruction.DiagonalWalkActualStandardSignedRecovery31

/-! The paper's unmarked reconstruction on the two actual canonical
closed-point supports. The two normalized comparisons are constructed
using the exact projective quotient pair, and the Hochschild model
is the literal Walk Standard specialized from the named laws.
The cross-chart OnPerfect premise remains the paper's premise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk
open Axis.MatrixBar.FirstJet BRTV BRTV.SYStalk.OmegaCup31
universe u v w

variable {k I I' : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {J : Type v} {J' : Type w} [Fintype J] [Fintype J']
variable (A : Split k I J) (B : Split k I' J')
variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
variable (e : R₀ ≃ₐ[k] Hyp A.potential) (e' : R₁ ≃ₐ[k] Hyp B.potential)
attribute [local irreducible] BRTV.Source.presentation

theorem recover_canonicalConstructedProjective_fromPublished31
    (Js : ∀ C : Category.{u,u,0} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : Category.{u,u,u+1} k, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
    (sq : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (pa : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R₀)
      (F:=A.normalized.potential) (BRTV.Source.presentation A e))
    (pb : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I') (R:=R₁)
      (F:=B.normalized.potential) (BRTV.Source.presentation B e'))
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R₀)).supported
      (actualSYReferenceSingularity31 k (R:=R₁)).supported) :
    A.normalized.Recovered B.normalized :=
  A.recover_signed_fromPublished31 B Js Jl Ks Kl Ka Kd sq nz nz'
    (actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz pa)
    (actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' pb) p

#print axioms recover_canonicalConstructedProjective_fromPublished31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
