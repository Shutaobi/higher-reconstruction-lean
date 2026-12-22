import D5ActualOriginalWireOrbitUnitDilation

/-! Reads for the checked original Wire unit dilation. Its restriction
to the literal Cartan polynomial ring scales all five ordered roots,
and its three original coordinate reads retain the weights (4,2,3). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def originalOldCartanDilation (s : Kˣ) : OriginalParameters K →+* OriginalParameters K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C (s : K) * MvPolynomial.X j)

private theorem originalOldCartanDilation_onUniversal (s : Kˣ) :
    (actualCartanUniversalUnitDilation K s).toRingHom.comp (actualCartanUniversalScalar :
      OriginalParameters K →+* ActualCartanUniversalRing K) =
      actualCartanUniversalScalar.comp (originalOldCartanDilation K s) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualCartanUniversalDilation K (s : K)
        (actualCartanUniversalScalar (MvPolynomial.C a)) =
      actualCartanUniversalScalar (originalOldCartanDilation K s (MvPolynomial.C a))
    rw [originalOldCartanDilation, MvPolynomial.eval₂Hom_C]
    exact actualCartanUniversalDilation_ground K (s : K) a
  · intro j
    change actualCartanUniversalDilation K (s : K)
        (actualCartanUniversalScalar (MvPolynomial.X j)) =
      actualCartanUniversalScalar (originalOldCartanDilation K s (MvPolynomial.X j))
    rw [originalOldCartanDilation, MvPolynomial.eval₂Hom_X', map_mul]
    exact actualCartanUniversalOrbitValue_read_root (RingHom.id (ActualCartanUniversalRing K))
      (actualCartanUniversalGroundRing K (s : K)) j

variable (i : K) (hi : i^2 = -1)

theorem originalWireUnitDilation_reads_Cartan (s : Kˣ) :
    (originalWireUnitDilation i hi s).toRingHom.comp (originalBToSurface K) =
      (originalBToSurface K).comp (originalOldCartanDilation K s) := by
  let e := actualWireCartanSurfaceEquiv K i hi
  apply RingHom.ext
  intro b
  apply e.injective
  change e (e.symm (actualCartanUniversalUnitDilation K s (e (originalBToSurface K b)))) =
    e (originalBToSurface K (originalOldCartanDilation K s b))
  have hb : e (originalBToSurface K b) = actualCartanUniversalScalar b :=
    actualWireCartanSurfaceEquiv_originalB K i hi b
  have hs : e (originalBToSurface K (originalOldCartanDilation K s b)) =
      actualCartanUniversalScalar (originalOldCartanDilation K s b) :=
    actualWireCartanSurfaceEquiv_originalB K i hi _
  rw [e.apply_symm_apply, hb, hs]
  exact DFunLike.congr_fun (originalOldCartanDilation_onUniversal K s) b

theorem originalWireUnitDilation_reads_fibre (s : Kˣ) (j : Fin 3) :
    let z := (actualWireCartanSurfaceEquiv K i hi).symm
      (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j))
    originalWireUnitDilation i hi s z =
      originalBToSurface K (MvPolynomial.C ((s : K)^actualD5CartanFibreWeight j)) * z := by
  let e := actualWireCartanSurfaceEquiv K i hi
  let z : ActualCartanUniversalRing K :=
    Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j)
  have h := actualCartanUniversalOrbitValue_read_fibre (RingHom.id (ActualCartanUniversalRing K))
    (actualCartanUniversalGroundRing K (s : K)) j
  change actualCartanUniversalUnitDilation K s z =
      actualCartanUniversalGroundRing K (s : K)^actualD5CartanFibreWeight j * z at h
  change e.symm (actualCartanUniversalUnitDilation K s (e (e.symm z))) =
    originalBToSurface K (MvPolynomial.C ((s : K)^actualD5CartanFibreWeight j)) * e.symm z
  rw [e.apply_symm_apply, h, ← (actualCartanUniversalGroundRing K).map_pow, map_mul]
  change e.symm (actualCartanUniversalScalar
      (MvPolynomial.C ((s : K)^actualD5CartanFibreWeight j))) * e.symm z = _
  rw [actualWireCartanSurfaceEquiv_symm_originalB]

#print axioms originalWireUnitDilation_reads_Cartan
#print axioms originalWireUnitDilation_reads_fibre
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
end
