import HROriginalKMClosedVActualFibre
import HROriginalKMOriginalFieldFibrePairs
import HROriginalKMClosedWireOriginScalar

/-! Surjective polynomial reads into the genuine whole closed
V charts, respecting their actual field scalar and old marks. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface HROriginalKMOriginalFieldFibrePairs
open HROriginalKMOriginalCartanBase HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev ClosedVField (r : Fin 5) := originalSixFieldWhole K c i hi (residue c) (some r)

local instance closedVFieldRing (r : Fin 5) : CommRing (ClosedVField K c i hi r) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def closedVActualPolynomialRead (r : Fin 5) : ClosedVPivotPoly K →+* ClosedVField K c i hi r :=
  (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)).comp
    (closedVPivotRestore K r)

theorem closedVActualPolynomialRead_equiv (r : Fin 5) (P : ClosedVPivotPoly K) :
    closedVActualFibreEquiv K c i hi r (closedVActualPolynomialRead K c i hi r P) = closedVHypersurfaceRead K r P := by
  change closedVActualFibreEquiv K c i hi r ((originalChartFieldFibre_oldWireRead c
    (originalPivotSurfaceScalar K r) i hi (residue c)) (closedVPivotRestore K r P)) = _
  rw [closedVActualFibreEquiv_read]
  exact congrArg (closedVHypersurfaceRead K r) (DFunLike.congr_fun (closedVPivotSpecialize_split K r) P)

theorem closedVActualPolynomialRead_surjective (r : Fin 5) :
    Function.Surjective (closedVActualPolynomialRead K c i hi r) := by
  intro z
  have hs : Function.Surjective (closedVHypersurfaceRead K r) := Ideal.Quotient.mk_surjective
  obtain ⟨P,hP⟩ := hs (closedVActualFibreEquiv K c i hi r z)
  exact ⟨P,(closedVActualFibreEquiv K c i hi r).injective
    ((closedVActualPolynomialRead_equiv K c i hi r P).trans hP)⟩

theorem closedVActualPolynomialRead_X (r : Fin 5) (j : Bool) :
    closedVActualPolynomialRead K c i hi r (MvPolynomial.X j) =
      originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
        (eAtMk K r (MvPolynomial.X j)) := by
  have h : closedVPivotRestore K r (MvPolynomial.X j) = eAtMk K r (MvPolynomial.X j) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  exact congrArg (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)) h

omit [CharZero K] in
private theorem originalPivotSurfaceGround (r : Fin 5) (a : K) :
    originalPivotSurfaceScalar K r (originalWireGround K a) = eAtCoeff K r (MvPolynomial.C a) := by
  have h₁ : originalBToSurface K (MvPolynomial.C a) = originalWireGround K a := by
    change Ideal.Quotient.mk _ (MvPolynomial.C
        (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a))) = _
    rw [MvPolynomial.rename_C]
    rfl
  have h₂ : originalResidualBScalar K r (MvPolynomial.C a) = eAtCoeff K r (MvPolynomial.C a) := by
    change eAtCoeff K r (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a)) = _
    rw [MvPolynomial.rename_C]
  have h := DFunLike.congr_fun (originalPivotSurfaceScalar_Cartan K r) (MvPolynomial.C a)
  change originalPivotSurfaceScalar K r (originalBToSurface K (MvPolynomial.C a)) =
    originalResidualBScalar K r (MvPolynomial.C a) at h
  rw [h₁, h₂] at h
  exact h

theorem closedVActualPolynomialRead_C (r : Fin 5) (a : K) :
    closedVActualPolynomialRead K c i hi r (MvPolynomial.C a) =
      originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K r) i hi (residue c) a := by
  let q := originalPivotSurfaceScalar K r
  let F := originalChartFieldFibre_oldWireRead c q i hi (residue c)
  let G := originalChartFieldFibre_scalar c q i hi (residue c)
  let μ := originalWireClosedScalar K c i hi
  let b := originalWireGround K a
  have h₀ : closedVPivotRestore K r (MvPolynomial.C a) = eAtCoeff K r (MvPolynomial.C a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have h := congrArg (fun f : CommRingCat.of (HROriginalWireBase.Surface K) ⟶
      CommRingCat.of (ClosedVField K c i hi r) => f.hom b)
    (originalChartFieldFibre_isPushout_overWire c q i hi (residue c)).w
  change F (q b) = G (μ b) at h
  change F (closedVPivotRestore K r (MvPolynomial.C a)) = G a
  rw [h₀, ← originalPivotSurfaceGround K r a]
  change F (q b) = G a
  rw [h, originalWireClosedScalar_ground]

#print axioms closedVActualPolynomialRead_equiv
#print axioms closedVActualPolynomialRead_surjective
#print axioms closedVActualPolynomialRead_X
#print axioms closedVActualPolynomialRead_C
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
