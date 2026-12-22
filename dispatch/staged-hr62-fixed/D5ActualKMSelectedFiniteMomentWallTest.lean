import D5ActualKMMomentMaskTraceSupport
import D5ActualOriginalKMFiniteMomentPolynomialIso

/-! Exact generic scalar point of a selected finite moment wall, in
the original ordered Cartan marking. Changing to finite moment
coordinates takes the selected literal wall equation to one variable. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSelectedFiniteMomentWallTestRaw (j : Fin 5) :
    OriginalParameters K →+* MvPolynomial (Fin 5) K :=
  (actualKMMomentMask K j).comp (originalKMFiniteMomentEquiv K).symm.toRingHom

theorem actualKMSelectedFiniteMomentWallTestRaw_reads (j k : Fin 5) :
    actualKMSelectedFiniteMomentWallTestRaw K j (originalKMExtendedMoment K (some k)) =
      actualKMMomentMask K j (MvPolynomial.X k) := by
  let e := originalKMFiniteMomentEquiv K
  have h0 : e.symm (originalKMExtendedMoment K (some k)) = MvPolynomial.X k :=
    (congrArg (fun x => e.symm x) (originalKMFiniteMomentEquiv_reads K k).symm).trans
      (e.symm_apply_apply (MvPolynomial.X k))
  exact congrArg (fun x => actualKMMomentMask K j x) h0

theorem actualKMSelectedFiniteMomentWallTestRaw_C (j : Fin 5) (c : K) :
    actualKMSelectedFiniteMomentWallTestRaw K j (MvPolynomial.C c) = MvPolynomial.C c := by
  let e := originalKMFiniteMomentEquiv K
  have he : e (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.eval₂Hom_C _ _ _
  have h0 : e.symm (MvPolynomial.C c) = MvPolynomial.C c :=
    (congrArg (fun x => e.symm x) he.symm).trans (e.symm_apply_apply (MvPolynomial.C c))
  exact (congrArg (fun x => actualKMMomentMask K j x) h0).trans (MvPolynomial.eval₂Hom_C _ _ _)

def actualKMSelectedFiniteMomentWallIdeal (j : Fin 5) : Ideal (OriginalParameters K) :=
  Ideal.span ({originalKMExtendedMoment K (some j)} : Set (OriginalParameters K))

abbrev ActualKMSelectedFiniteMomentWallBase (j : Fin 5) :=
  OriginalParameters K ⧸ actualKMSelectedFiniteMomentWallIdeal K j

private theorem actualKMSelectedFiniteMomentWallTestRaw_kills (j : Fin 5) :
    actualKMSelectedFiniteMomentWallIdeal K j ≤ RingHom.ker (actualKMSelectedFiniteMomentWallTestRaw K j) := by
  apply Ideal.span_le.mpr
  intro a ha
  have h : a = originalKMExtendedMoment K (some j) := Set.mem_singleton_iff.mp ha
  subst a
  apply RingHom.mem_ker.mpr
  rw [actualKMSelectedFiniteMomentWallTestRaw_reads, actualKMMomentMask_X, if_pos rfl]

def actualKMSelectedFiniteMomentWallTest (j : Fin 5) :
    ActualKMSelectedFiniteMomentWallBase K j →+* MvPolynomial (Fin 5) K :=
  Ideal.Quotient.lift (actualKMSelectedFiniteMomentWallIdeal K j)
    (actualKMSelectedFiniteMomentWallTestRaw K j)
    (fun _ h => RingHom.mem_ker.mp (actualKMSelectedFiniteMomentWallTestRaw_kills K j h))

theorem actualKMSelectedFiniteMomentWallTest_read (j : Fin 5) (x : OriginalParameters K) :
    actualKMSelectedFiniteMomentWallTest K j (Ideal.Quotient.mk (actualKMSelectedFiniteMomentWallIdeal K j) x) =
      actualKMSelectedFiniteMomentWallTestRaw K j x := by
  simp only [actualKMSelectedFiniteMomentWallTest, Ideal.Quotient.lift_mk]

#print axioms actualKMSelectedFiniteMomentWallTestRaw_reads
#print axioms actualKMSelectedFiniteMomentWallTestRaw_C
#print axioms actualKMSelectedFiniteMomentWallTest_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
