import HigherReconstruction.DiagonalSignedStandard
import HigherReconstruction.DiagonalBRTVOnPerfect

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BRTV
namespace Split
universe u w w'
variable {k : Type u} [Field k] [CharZero k]
    {I I' : Type u} {J : Type w} {J' : Type w'}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype J] [Fintype J'] (A : Split k I J) (B : Split k I' J')
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁]
  [IsLocalRing R₀] [IsLocalRing R₁]
  {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
  (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
  (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
  {S : Singularity k R₀} {T : Singularity k R₁}
  (U : Singularity.Comparison A e S) (V : Singularity.Comparison B e' T)
  (H : Hoch.Standard.{u,u} k)
include s nz nz' U V H

/-- Unmarked §2.1(i) to the actual residual dg zigzag without any
coordinate comparison assumption. The chosen BRTV/PV comparisons
and ordinary Keller restriction theorem remain separate inputs. -/
theorem recover_signed (p : OnPerfect S.supported T.supported) :
    A.normalized.Recovered B.normalized :=
  A.recover_morita B s nz nz' U V H.uniform p

#print axioms recover_signed
#check recover_signed
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end
