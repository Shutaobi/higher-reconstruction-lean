import HigherReconstruction.HHBarCharPrismPrincipalJetConeDifferentialRep31

/-! Bundle the existing representative equalities. This compares the
literal quotient of the original cone to the cone of the very same
reduced chain map, without a flatness statement. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower
universe u v
variable {R : Type u} [CommRing R] {D E : Cochain.{u,v} R} (f : Chain D E) (r : R)

def principalScalarJetChain31 :
    Chain (principalScalarJetCochain31 D r) (principalScalarJetCochain31 E r) where
  app n := principalScalarJetTermMap31 D E r n n (f.app n)
  comm n x := by
    obtain ⟨z, rfl⟩ := (principalScalarSub31 D r n).mkQ_surjective x
    exact principalScalarJetChainApp_comm_mk31 f r n z

theorem principalScalarJetChain_app_mk31 (n : ℤ) (x : D.X n) :
    (principalScalarJetChain31 f r).app n (principalScalarReduction31 D r n x) =
      principalScalarReduction31 E r n (f.app n x) :=
  principalScalarJetTermMap_mk31 D E r n n (f.app n) x

def principalScalarJetSameCone31 :
    Chain (principalScalarJetCochain31 (mappingCone f) r)
      (mappingCone (principalScalarJetChain31 f r)) where
  app n := (principalScalarConePair31 f r n).toLinearMap
  comm n z := by
    obtain ⟨⟨y, x⟩, rfl⟩ := (principalScalarSub31 (mappingCone f) r n).mkQ_surjective z
    change (mappingCone (principalScalarJetChain31 f r)).d n
        (principalScalarConePair31 f r n (principalScalarReduction31 (mappingCone f) r n (y, x))) =
      principalScalarConePair31 f r (n + 1)
        ((principalScalarJetCochain31 (mappingCone f) r).d n
          (principalScalarReduction31 (mappingCone f) r n (y, x)))
    rw [principalScalarConePair_mk31]
    exact (principalScalarConePair_d_mk31 f r n y x).symm

def principalScalarJetSameConeInv31 :
    Chain (mappingCone (principalScalarJetChain31 f r))
      (principalScalarJetCochain31 (mappingCone f) r) where
  app n := (principalScalarConePair31 f r n).symm.toLinearMap
  comm n z := by
    let A := principalScalarJetCochain31 (mappingCone f) r
    let B := mappingCone (principalScalarJetChain31 f r)
    let e := principalScalarConePair31 f r
    apply (e (n + 1)).injective
    change e (n + 1) (A.d n ((e n).symm z)) =
      e (n + 1) ((e (n + 1)).symm (B.d n z))
    rw [LinearEquiv.apply_symm_apply]
    have hc := (principalScalarJetSameCone31 f r).comm n ((e n).symm z)
    change B.d n (e n ((e n).symm z)) = e (n + 1) (A.d n ((e n).symm z)) at hc
    rw [LinearEquiv.apply_symm_apply] at hc
    exact hc.symm

theorem principalScalarJetSameCone_inv_hom31 (n : ℤ)
    (z : (principalScalarJetCochain31 (mappingCone f) r).X n) :
    (principalScalarJetSameConeInv31 f r).app n ((principalScalarJetSameCone31 f r).app n z) = z :=
  (principalScalarConePair31 f r n).symm_apply_apply z

theorem principalScalarJetSameCone_hom_inv31 (n : ℤ)
    (z : (mappingCone (principalScalarJetChain31 f r)).X n) :
    (principalScalarJetSameCone31 f r).app n ((principalScalarJetSameConeInv31 f r).app n z) = z :=
  (principalScalarConePair31 f r n).apply_symm_apply z

#print axioms principalScalarJetChain_app_mk31
#print axioms principalScalarJetSameCone_inv_hom31
#print axioms principalScalarJetSameCone_hom_inv31
end HigherReconstruction.DiagonalTriangle
