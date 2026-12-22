import HigherReconstruction.DiagonalBRTVActualSYBRTVInverseCokerLaw31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVRaw

/-! Direct original Raw application with the *actual* SY as the
singularity model and a given genuine normalized BRTV ψ. It does
not introduce another named ordinary Σ equivalence or assume an
old Raw's Entry or PV. The original marked presentation and its
cone convention are the exact original enhancement inputs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u v
variable {k I R : Type u} {J : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [IsLocalRing R] [Algebra k R]
variable (A : Split k I J) (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
attribute [local irreducible] Source.presentation
set_option maxRecDepth 4300

def actualSYFixedRawOfBRTVInverse31
    (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R)
    (h : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e) (Source.regular_fibre A nz) ψ)
    (original : Presentation (actualSYReferenceSingularity31 k (R:=R)) Z K)
    (cones : Z.ConeConvention) : Source.Raw A e Z K where
  singular := actualSYReferenceSingularity31 k (R:=R)
  original := original
  orlov := actualSYBRTVOriginalOrlovOfInverseRoute31 k (Source.presentation A e) ψ
  coker := actualSYBRTVOriginalOrlovOfInverseRoute_entry31 k
    (Source.presentation A e) (Source.regular_fibre A nz) ψ h
  pv := actualSYReferenceKoszul31 k (Source.presentation A e)
  cones := cones

theorem actualSYFixedRawOfBRTVInverse_forward31
    (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R)
    (h : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e) (Source.regular_fibre A nz) ψ)
    (original : Presentation (actualSYReferenceSingularity31 k (R:=R)) Z K)
    (cones : Z.ConeConvention) (b : Affine A.normalized.potential) :
    (actualSYFixedRawOfBRTVInverse31 A e nz ψ h original cones).orlov.forward b = ψ := rfl

theorem actualSYFixedRawOfBRTVInverse_supported31
    (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R)
    (h : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e) (Source.regular_fibre A nz) ψ)
    (original : Presentation (actualSYReferenceSingularity31 k (R:=R)) Z K)
    (cones : Z.ConeConvention) :
    Nonempty (Route A.normalized.chart.geometry (Z.full (L.thickOf K)).world.enhancement) :=
  (actualSYFixedRawOfBRTVInverse31 A e nz ψ h original cones).supported nz

#print axioms actualSYFixedRawOfBRTVInverse31
#print axioms actualSYFixedRawOfBRTVInverse_forward31
#print axioms actualSYFixedRawOfBRTVInverse_supported31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
