import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetOrlov31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVRaw

/-! Consume the same constructed-projective τ and Entry at the frozen
normalized chart, with the exact existing original Presentation and
cone convention. That actual original enhancement marking is still
supplied separately; neither the marked point nor its route is invented. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open Fibre
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
attribute [local irreducible] Source.presentation

local notation "srcFib" => Source.presentation A e
local notation "srcAff" => Source.regular_fibre A nz
local notation "srcRef" => actualSYReferenceSingularity31 k (R:=R)

variable (Q : NativeAllKoszulPerfectFree31 (srcFib))
variable (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
variable (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
variable (hK : NativeAllKoszulPublishedVerdier31 (srcFib) Q) (hCW : CW93PublishedFiniteStatement31 k R)
variable (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k (srcFib))
variable (original : Presentation (srcRef) Z K) (cones : Z.ConeConvention)

def actualSYFixedRawOfConstructedProjectiveQuartet31 : Source.Raw A e Z K where
  singular := srcRef
  original := original
  orlov := actualConstructedProjectiveOrlov31
    (srcFib) Q (srcAff) hNamed hLift hK hCW d hcard hObj hOn
  coker := actualConstructedProjectiveOrlov_entry31
    (srcFib) Q (srcAff) hNamed hLift hK hCW d hcard hObj hOn
  pv := actualSYReferenceKoszul31 k (srcFib)
  cones := cones

theorem actualSYFixedRawOfConstructedProjectiveQuartet_forward31
    (b : Affine A.normalized.potential) :
    (actualSYFixedRawOfConstructedProjectiveQuartet31
      A e nz Q hNamed hLift hK hCW d hcard hObj hOn original cones).orlov.forward b =
    actualConstructedProjectiveSYSmallRoute31
      (srcFib) Q (srcAff) hNamed hLift hK hCW d hcard hObj hOn :=
  actualConstructedProjectiveOrlov_forward31
    (srcFib) Q (srcAff) hNamed hLift hK hCW d hcard hObj hOn b

theorem actualSYFixedRawOfConstructedProjectiveQuartet_supported31 :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  (actualSYFixedRawOfConstructedProjectiveQuartet31
    A e nz Q hNamed hLift hK hCW d hcard hObj hOn original cones).supported nz

#print axioms actualSYFixedRawOfConstructedProjectiveQuartet31
#print axioms actualSYFixedRawOfConstructedProjectiveQuartet_forward31
#print axioms actualSYFixedRawOfConstructedProjectiveQuartet_supported31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
