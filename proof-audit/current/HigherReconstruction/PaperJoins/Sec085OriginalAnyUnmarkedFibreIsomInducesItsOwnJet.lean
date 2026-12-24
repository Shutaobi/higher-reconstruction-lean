import HigherReconstruction.PaperJoins.Sec085ActualUnmarkedOriginalFamilyFibreAnd22JetDistinguishParameter
import HigherReconstruction.FVGerm
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The ARBITRARY given isomorphism of completed fibres of H(s) induces
the quotient isomorphism of the SAME two four-axis 22-jets. Commutation
is on every original representative, with no coordinate flags, no use of
"c=d then take identity", no assumed local/continuous isomorphism, and
no special choice of source field automorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K] [CharZero K]
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 450000

attribute [local instance] originalFibreCoefficients85

private def inducedGivenUnmarkedHcJet85 {c d : K} (e : Local.BaseRing c ≃ₐ[K] Local.BaseRing d) :
    Jets22.Germ c ≃ₐ[K] Jets22.Germ d := by
  letI : IsLocalRing (Local.BaseRing d) := Moment.Transfer.local_ring d
  have h : ((Affine.maximal c).map e.toRingEquiv.toRingHom).IsMaximal :=
    (Ideal.isMaximal_map_iff_of_bijective (f:=e.toRingEquiv.toRingHom)
      (I:=Affine.maximal c) e.bijective).2 (Affine.germ_maximal c)
  have hmap : (Affine.maximal c).map e.toRingEquiv.toRingHom=Affine.maximal d :=
    (IsLocalRing.eq_maximalIdeal h).trans (IsLocalRing.eq_maximalIdeal (Affine.germ_maximal d)).symm
  apply Ideal.quotientEquivAlg _ _ e
  rw [Ideal.map_pow]
  exact congrArg (fun I : Ideal (Local.BaseRing d) => (I^(23:ℕ) : Ideal (Local.BaseRing d))) hmap.symm

private theorem inducedGivenUnmarkedHcJetRead85 {c d : K}
    (e : Local.BaseRing c ≃ₐ[K] Local.BaseRing d) (x : Local.BaseRing c) :
    inducedGivenUnmarkedHcJet85 e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x) := rfl

theorem originalAnyUnmarkedIsomInducesItsOwn22JetOnAllRepresentatives85 {c d : K}
    (e : originalParameterFibre85 c ≃ₐ[K] originalParameterFibre85 d) :
    ∃ j : OriginalTotalFamilyJet85 c ≃ₐ[K] OriginalTotalFamilyJet85 d,
     (∀ x : originalParameterFibre85 c, j (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x)) ∧ c=d := by
  let ec := originalFibreOverCoefficients85 c
  let ed := originalFibreOverCoefficients85 d
  let h := (ec.symm.trans e).trans ed
  let hc := originalJetOverCoefficients85 c
  let hd := originalJetOverCoefficients85 d
  let hj := inducedGivenUnmarkedHcJet85 h
  let j := (hc.trans hj).trans hd.symm
  refine ⟨j,?_,Jets22.intrinsic_iff.mp ⟨hj⟩⟩
  intro x
  apply hd.injective
  change hd (hd.symm (hj (hc (Ideal.Quotient.mk _ x)))) = hd (Ideal.Quotient.mk _ (e x))
  rw [hd.apply_symm_apply]
  change hj (Ideal.Quotient.mk _ (ec x)) = Ideal.Quotient.mk _ (ed (e x))
  rw [inducedGivenUnmarkedHcJetRead85]
  change Ideal.Quotient.mk _ (ed (e (ec.symm (ec x)))) = _
  rw [ec.symm_apply_apply]

#print axioms originalAnyUnmarkedIsomInducesItsOwn22JetOnAllRepresentatives85
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
