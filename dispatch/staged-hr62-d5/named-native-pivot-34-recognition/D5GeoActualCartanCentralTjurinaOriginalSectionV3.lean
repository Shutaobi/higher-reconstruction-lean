import D5GeoActualCartanCentralTjurinaOriginalIdealMap

/-! Comparison with the literal t=0 section of the completed
Katz–Morrison target. The original variable u is the actual image
of y and the whole original H₀ is killed in the Tjurina quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalDuValTjurinaEquiv : (Chart.Ring3 K ⧸ originalDuValTjurinaIdeal K) ≃+* CentralTjurina.Ring K :=
  (Ideal.quotientEquiv (originalDuValTjurinaIdeal K) (formalJacobianIdeal K)
    (oldTjurinaAmbientEquiv K).toRingEquiv (originalDuValTjurinaIdeal_map K).symm).trans
      (formalTjurinaEquiv K)

theorem originalDuValTjurinaEquiv_mk (f : Chart.Ring3 K) :
    originalDuValTjurinaEquiv K (Ideal.Quotient.mk (originalDuValTjurinaIdeal K) f) =
      formalTjurinaRead K (oldTjurinaAmbientEquiv K f) := by
  rw [originalDuValTjurinaEquiv, RingEquiv.trans_apply, Ideal.quotientEquiv_mk, formalTjurinaEquiv_mk]
  rfl

private def oldCentralTjurinaRead : Chart.Ring3 K →+* CentralTjurina.Ring K :=
  (formalTjurinaRead K).comp (oldTjurinaAmbientEquiv K).toRingHom

private theorem oldCentralTjurinaRead_kills :
    originalD5DuValIdeal K ≤ RingHom.ker (oldCentralTjurinaRead K) := by
  apply Ideal.span_le.mpr
  intro p hp
  have he : p = originalD5DuValEquation K := Set.mem_singleton_iff.mp hp
  subst p
  change originalD5DuValEquation K ∈ RingHom.ker (oldCentralTjurinaRead K)
  apply (RingHom.mem_ker (f := oldCentralTjurinaRead K)).mpr
  change formalTjurinaRead K (oldTjurinaAmbientEquiv K (originalD5DuValEquation K)) = 0
  rw [oldTjurinaAmbientEquiv_reads_DuValEquation, formalTjurinaRead_on_polynomial]
  change Ideal.Quotient.mk (jacobianIdeal K) (ActualCartanFibrePolynomial (0 : Vec K)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, jacobianIdeal]
  exact Ideal.subset_span (by simp)

def originalDuValToTjurina : OriginalD5DuValRing K →+* CentralTjurina.Ring K :=
  Ideal.Quotient.lift _ (oldCentralTjurinaRead K) (fun _ hp =>
    RingHom.mem_ker.mp (oldCentralTjurinaRead_kills K hp))

theorem originalDuValToTjurina_mk (f : Chart.Ring3 K) :
    originalDuValToTjurina K (Ideal.Quotient.mk (originalD5DuValIdeal K) f) =
      formalTjurinaRead K (oldTjurinaAmbientEquiv K f) := rfl

def originalTargetCentralToTjurina (c : K) :
    (Local.BaseRing c ⧸ originalD5TargetTimeIdeal c) →+* CentralTjurina.Ring K :=
  (originalDuValToTjurina K).comp (originalD5TargetCentralDuValEquiv K c).toRingHom

theorem originalTargetCentralToTjurina_mk (c : K) (f : S K) :
    originalTargetCentralToTjurina K c
      (Ideal.Quotient.mk (originalD5TargetTimeIdeal c) (Ideal.Quotient.mk (Local.equation c) f)) =
      formalTjurinaRead K (oldTjurinaAmbientEquiv K (d5centralCut K f)) := by
  change originalDuValToTjurina K (originalD5TargetCentralDuValEquiv K c
    (Ideal.Quotient.mk (originalD5TargetTimeIdeal c) (Ideal.Quotient.mk (Local.equation c) f))) = _
  rw [originalD5TargetCentralDuValEquiv_read, originalDuValToTjurina_mk]

#print axioms originalDuValTjurinaEquiv_mk
#print axioms originalDuValToTjurina_mk
#print axioms originalTargetCentralToTjurina_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
