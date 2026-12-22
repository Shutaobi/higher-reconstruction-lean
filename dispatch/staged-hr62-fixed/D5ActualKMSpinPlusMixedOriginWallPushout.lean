import D5ActualKMSpinPlusMixedOriginDesc

/-! The second coefficient square is a genuine pushout on the original
mixed ambient before imposing the equation of the line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory CategoryTheory.Limits
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinMixedOriginPushoutSquare :
    CommRingCat.ofHom (actualKMSpinPlusWallCartanOrigin K) ≫
        CommRingCat.ofHom (actualKMSpinPlusMixedOriginFromK K) =
      CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K) ≫
        CommRingCat.ofHom (actualKMSpinPlusMixedWallToOrigin K) := by
  apply CommRingCat.hom_ext
  exact (actualKMSpinPlusMixedWallToOrigin_onWallBase K).symm

theorem actualKMSpinPlusMixedOrigin_fromWall_isPushout :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallCartanOrigin K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedOriginFromK K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedWallToOrigin K)) := by
  let w := actualKMSpinMixedOriginPushoutSquare K
  refine ⟨⟨w⟩,⟨PushoutCocone.IsColimit.mk w (fun s => CommRingCat.ofHom (actualKMSpinMixedOriginDesc K s))
    ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change actualKMSpinMixedOriginDesc K s (actualKMSpinPlusMixedOriginRead K
      (actualKMSpinPlusMixedAmbientCartan K (MvPolynomial.C a))) = s.inl.hom a
    rw [actualKMSpinMixedOriginDesc_read]
    let x := actualKMSpinPlusWallRead K (MvPolynomial.C a)
    have e := congrArg (fun b : CommRingCat.of (ActualKMSpinPlusWallBase K) ⟶ s.pt => b.hom x)
      s.condition
    change s.inl.hom (actualKMSpinPlusWallCartanOrigin K (actualKMSpinPlusWallRead K (MvPolynomial.C a))) =
      s.inr.hom (actualKMSpinPlusMixedWallFromBase K (actualKMSpinPlusWallRead K (MvPolynomial.C a))) at e
    have h : actualKMSpinPlusWallCartanOrigin K (actualKMSpinPlusWallRead K (MvPolynomial.C a)) = a := by
      change MvPolynomial.eval (fun _ : Fin 5 => 0) (MvPolynomial.C a) = a
      rw [MvPolynomial.eval_C]
    exact (e.trans (congrArg s.inr.hom (actualKMSpinPlusMixedWallFromBase_read K _))).symm.trans
      (congrArg s.inl.hom h)
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := (show Function.Surjective (actualKMSpinPlusMixedWallRead K) from
      Ideal.Quotient.mk_surjective) x
    change actualKMSpinMixedOriginDesc K s (actualKMSpinPlusMixedWallToOrigin K
      (actualKMSpinPlusMixedWallRead K a)) = s.inr.hom (actualKMSpinPlusMixedWallRead K a)
    rw [actualKMSpinPlusMixedWallToOrigin_read,actualKMSpinMixedOriginDesc_read]
  · intro s m _ hr
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := (show Function.Surjective (actualKMSpinPlusMixedOriginRead K) from
      Ideal.Quotient.mk_surjective) x
    exact congrArg (fun b : CommRingCat.of (ActualKMSpinPlusMixedWallAmbient K) ⟶ s.pt =>
      b.hom (actualKMSpinPlusMixedWallRead K a)) hr

#print axioms actualKMSpinPlusMixedOrigin_fromWall_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
