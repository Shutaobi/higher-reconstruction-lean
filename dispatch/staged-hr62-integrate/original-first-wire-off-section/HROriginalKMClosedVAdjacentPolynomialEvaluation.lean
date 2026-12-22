import HROriginalKMClosedVActualAdjacentCoordinates
import HROriginalKMClosedVNilAxisMultiply

/-! Polynomial evaluation on the genuine ordered adjacent
field-pair arrows, with their one common actual K scalar. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalChartFieldFibre
open GenericDoubleRoot Weyl Singular
open Polynomial (C X)
universe u
variable (K : Type u) [Field K]

private theorem eval_axis_generic {B : Type u} [CommRing B] (f : ClosedVPivotPoly K →+* B)
    (k : K →+* B) (h : ∀ a, f (MvPolynomial.C a) = k a) (j : Bool) (P : Polynomial K) :
    f (closedVAxisRestore K j P) = Polynomial.eval₂RingHom k (f (MvPolynomial.X (!j))) P := by
  have hF : f.comp (closedVAxisRestore K j) = Polynomial.eval₂RingHom k (f (MvPolynomial.X (!j))) := by
    apply Polynomial.ringHom_ext
    · intro a
      change f (closedVAxisRestore K j (C a)) = Polynomial.eval₂RingHom k (f (MvPolynomial.X (!j))) (C a)
      rw [closedVAxisRestore_C_read]
      simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using h a
    · change f (closedVAxisRestore K j X) = Polynomial.eval₂RingHom k (f (MvPolynomial.X (!j))) X
      rw [closedVAxisRestore_X_read, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact DFunLike.congr_fun hF P

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1) (j : Fin 4)
local instance closedVPivotPairChartRing : CommRing (OriginalClosedAdjacentPairRing K c i hi j) :=
  originalChartFieldFibreCommRing c
    (HROriginalKMSixArcPairPrincipal.originalSixSurfacePair K (some j.castSucc) (some j.succ)) i hi (residue c)

theorem closedVAdjPolyFst_axis (b : Bool) (P : Polynomial K) :
    closedVAdjPolyFst K c i hi j (closedVAxisRestore K b P) =
      Polynomial.eval₂RingHom (closedVAdjScalar K c i hi j)
        (closedVAdjPolyFst K c i hi j (MvPolynomial.X (!b))) P :=
  eval_axis_generic K (closedVAdjPolyFst K c i hi j) (closedVAdjScalar K c i hi j)
    (closedVAdjPolyFst_C K c i hi j) b P

theorem closedVAdjPolySnd_axis (b : Bool) (P : Polynomial K) :
    closedVAdjPolySnd K c i hi j (closedVAxisRestore K b P) =
      Polynomial.eval₂RingHom (closedVAdjScalar K c i hi j)
        (closedVAdjPolySnd K c i hi j (MvPolynomial.X (!b))) P :=
  eval_axis_generic K (closedVAdjPolySnd K c i hi j) (closedVAdjScalar K c i hi j)
    (closedVAdjPolySnd_C K c i hi j) b P

#print axioms closedVAdjPolyFst_axis
#print axioms closedVAdjPolySnd_axis
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
