import D5ActualOriginalC3PivotCutEquationRead

/-! Form the q₂ = 2 cut on the exact original closed fibre of the
middle pivot. Its whole cut ring is the dual-number quotient, not
merely a ring mapping onto the dual numbers. The old origin
comparison and the extension in a formal neighbourhood are separate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalC3MiddleFibreEquationIdeal : Ideal (ClosedVPivotPoly K) :=
  Ideal.span {closedVPrincipalEquation 2 (closedVp K) (closedVq K)}

abbrev OriginalC3TransverseLengthRing := Polynomial K ⧸ OriginalC3ClosedPivotSquareIdeal K

def originalC3ClosedPivotLengthRead : ClosedVPivotPoly K →+* OriginalC3TransverseLengthRing K :=
  (Ideal.Quotient.mk (OriginalC3ClosedPivotSquareIdeal K)).comp (closedVAxisRead K true 2)

theorem originalC3ClosedPivotLengthRead_ker :
    RingHom.ker (originalC3ClosedPivotLengthRead K) =
      OriginalC3MiddleFibreEquationIdeal K ⊔ closedVAxisIdeal K true 2 := by
  let f : ClosedVPivotPoly K →+* Polynomial K := closedVAxisRead K true 2
  change RingHom.ker ((Ideal.Quotient.mk (OriginalC3ClosedPivotSquareIdeal K)).comp f) = _
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← originalC3ClosedPivotCutRead_mapIdeal K]
  exact (Ideal.comap_map_of_surjective' f (closedVAxisRead_surjective K true 2) _).trans
    (congrArg (fun I : Ideal (ClosedVPivotPoly K) => OriginalC3MiddleFibreEquationIdeal K ⊔ I)
      (closedVAxisRead_ker K true 2))

private theorem originalC3ClosedPivotLengthRead_eq_zero :
    originalC3ClosedPivotLengthRead K (closedVPrincipalEquation 2 (closedVp K) (closedVq K)) = 0 := by
  apply RingHom.mem_ker.mp
  rw [originalC3ClosedPivotLengthRead_ker]
  exact le_sup_left (Ideal.mem_span_singleton_self _)

variable (c i : K) (hi : i ^ 2 = -1)

local instance originalC3ActualMiddleFibreRing : CommRing (ClosedVField K c i hi 2) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K (2 : Fin 5)) i hi (residue c)

def originalC3ActualClosedPivotCutMark : ClosedVField K c i hi 2 :=
  closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)

def originalC3ActualClosedPivotCutRead : ClosedVField K c i hi 2 →+* OriginalC3TransverseLengthRing K :=
  closedVActualBranchRead K c i hi 2 (originalC3ClosedPivotLengthRead K)
    (originalC3ClosedPivotLengthRead_eq_zero K)

theorem originalC3ActualClosedPivotCutRead_poly (a : ClosedVPivotPoly K) :
    originalC3ActualClosedPivotCutRead K c i hi (closedVActualPolynomialRead K c i hi 2 a) =
      originalC3ClosedPivotLengthRead K a :=
  closedVActualBranchRead_poly K c i hi 2 _ _ a

theorem originalC3ActualClosedPivotCutRead_surjective :
    Function.Surjective (originalC3ActualClosedPivotCutRead K c i hi) := by
  have hs : Function.Surjective (originalC3ClosedPivotLengthRead K) :=
    Ideal.Quotient.mk_surjective.comp (closedVAxisRead_surjective K true 2)
  intro z
  obtain ⟨a, h⟩ := hs z
  exact ⟨closedVActualPolynomialRead K c i hi 2 a, (originalC3ActualClosedPivotCutRead_poly K c i hi a).trans h⟩

private theorem originalC3ActualClosedPivotRead_ker :
    RingHom.ker (closedVActualPolynomialRead K c i hi 2) = OriginalC3MiddleFibreEquationIdeal K := by
  let a : ClosedVPivotPoly K →+* ClosedVField K c i hi 2 := closedVActualPolynomialRead K c i hi 2
  let e : ClosedVField K c i hi 2 ≃+* ClosedVHypersurface K 2 := closedVActualFibreEquiv K c i hi 2
  let m : ClosedVPivotPoly K →+* ClosedVHypersurface K 2 :=
    Ideal.Quotient.mk (OriginalC3MiddleFibreEquationIdeal K)
  have hm : e.toRingHom.comp a = m := RingHom.ext (closedVActualPolynomialRead_equiv K c i hi 2)
  calc
    RingHom.ker a = RingHom.ker (e.toRingHom.comp a) := (RingHom.ker_equiv_comp a e).symm
    _ = RingHom.ker m := congrArg (fun z : ClosedVPivotPoly K →+* ClosedVHypersurface K 2 => RingHom.ker z) hm
    _ = OriginalC3MiddleFibreEquationIdeal K := Ideal.mk_ker

theorem originalC3ActualClosedPivotCutRead_ker :
    RingHom.ker (originalC3ActualClosedPivotCutRead K c i hi) =
      Ideal.span {originalC3ActualClosedPivotCutMark K c i hi} := by
  let f : ClosedVField K c i hi 2 →+* OriginalC3TransverseLengthRing K :=
    originalC3ActualClosedPivotCutRead K c i hi
  let a : ClosedVPivotPoly K →+* ClosedVField K c i hi 2 := closedVActualPolynomialRead K c i hi 2
  let I := OriginalC3MiddleFibreEquationIdeal K
  let J := closedVAxisIdeal K true (2 : K)
  have ha : Function.Surjective a := closedVActualPolynomialRead_surjective K c i hi 2
  have hf : f.comp a = originalC3ClosedPivotLengthRead K :=
    RingHom.ext (originalC3ActualClosedPivotCutRead_poly K c i hi)
  have hj : Ideal.map a J = Ideal.span {originalC3ActualClosedPivotCutMark K c i hi} := by
    change Ideal.map a (Ideal.span {closedVAxisMark K true (2 : K)}) =
      Ideal.span {a (closedVAxisMark K true (2 : K))}
    rw [Ideal.map_span, Set.image_singleton]
  apply Ideal.comap_injective_of_surjective a ha
  calc
    _ = RingHom.ker (f.comp a) := RingHom.comap_ker f a
    _ = I ⊔ J := by rw [hf, originalC3ClosedPivotLengthRead_ker]
    _ = J ⊔ RingHom.ker a := by rw [originalC3ActualClosedPivotRead_ker K c i hi]; exact sup_comm _ _
    _ = (Ideal.map a J).comap a := (Ideal.comap_map_of_surjective' a ha J).symm
    _ = _ := congrArg (Ideal.comap a) hj

def originalC3ActualClosedPivotCutEquiv :
    (ClosedVField K c i hi 2 ⧸ Ideal.span {originalC3ActualClosedPivotCutMark K c i hi}) ≃+*
      OriginalC3TransverseLengthRing K :=
  (Ideal.quotEquivOfEq (originalC3ActualClosedPivotCutRead_ker K c i hi).symm).trans
    (RingHom.quotientKerEquivOfSurjective (originalC3ActualClosedPivotCutRead_surjective K c i hi))

theorem originalC3ActualClosedPivotCutEquiv_read (x : ClosedVField K c i hi 2) :
    originalC3ActualClosedPivotCutEquiv K c i hi (Ideal.Quotient.mk _ x) =
      originalC3ActualClosedPivotCutRead K c i hi x :=
  RingHom.quotientKerEquivOfSurjective_apply_mk (originalC3ActualClosedPivotCutRead_surjective K c i hi) x

#print axioms originalC3ClosedPivotLengthRead_ker
#print axioms originalC3ActualClosedPivotCutRead_poly
#print axioms originalC3ActualClosedPivotCutRead_ker
#print axioms originalC3ActualClosedPivotCutEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
