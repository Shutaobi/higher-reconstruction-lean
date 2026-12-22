import D5ActualKMChainSimpleWallOriginalOldPoint

/-! Both actual adjacent curves lie over one old V point on the
literal Cartan simple-root wall. The polynomial coordinate drops
from the map to the old contraction ring on all its generators. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u v
variable (K : Type u) [Field K]

private theorem actualOldVChartHom_ext {S : Type v} [CommRing S]
    (f g : OldVChart K →+* S)
    (hC : ∀ a, f (oldVCoeff K a) = g (oldVCoeff K a))
    (hX : f (oldVX K) = g (oldVX K)) (hY : f (oldVY K) = g (oldVY K)) : f = g := by
  have he : f.comp (oldVMk K) = g.comp (oldVMk K) := by
    apply MvPolynomial.ringHom_ext
    · exact hC
    · intro a
      cases a
      · exact hX
      · exact hY
  have hs : Function.Surjective (oldVMk K) := Ideal.Quotient.mk_surjective
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := hs x
  exact DFunLike.congr_fun he z

def actualKMChainSimpleWallOldVPoint (j : Fin 4) :
    OldVChart K →+* ActualKMChainSimpleWallBase K j :=
  (Polynomial.evalRingHom 0).comp (actualKMChainSimpleWallOldRead K j false)

private theorem actualKMChainSimpleWallCoeff_constant (j : Fin 4) :
    (Polynomial.C.comp (Polynomial.evalRingHom 0)).comp (actualKMChainSimpleWallCoeff K j) =
      actualKMChainSimpleWallCoeff K j := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply, actualKMChainSimpleWallCoeff]
  · intro a
    cases a <;> simp [RingHom.comp_apply, actualKMChainSimpleWallCoeff_X, actualKMChainSimpleWallCartanVariable]

theorem actualKMChainSimpleWallOldVPoint_reads (j : Fin 4) (right : Bool) :
    Polynomial.C.comp (actualKMChainSimpleWallOldVPoint K j) = actualKMChainSimpleWallOldRead K j right := by
  apply actualOldVChartHom_ext K
  · intro a
    simp only [actualKMChainSimpleWallOldVPoint, RingHom.comp_apply, actualKMChainSimpleWallOldRead_coeff]
    exact DFunLike.congr_fun (actualKMChainSimpleWallCoeff_constant K j) a
  · simp [actualKMChainSimpleWallOldVPoint, RingHom.comp_apply, actualKMChainSimpleWallOldRead_X]
  · simp [actualKMChainSimpleWallOldVPoint, RingHom.comp_apply, actualKMChainSimpleWallOldRead_Y]

theorem actualKMChainSimpleWallOldVPoint_v (j : Fin 4) :
    actualKMChainSimpleWallOldVPoint K j (oldVCoeff K (MvPolynomial.X none)) =
      -actualKMChainSimpleWallRead K j (MvPolynomial.X j.castSucc) := by
  simp [actualKMChainSimpleWallOldVPoint, RingHom.comp_apply, actualKMChainSimpleWallOldRead_coeff,
    actualKMChainSimpleWallCoeff_X, actualKMChainSimpleWallCartanVariable]

#print axioms actualKMChainSimpleWallOldVPoint_reads
#print axioms actualKMChainSimpleWallOldVPoint_v
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
