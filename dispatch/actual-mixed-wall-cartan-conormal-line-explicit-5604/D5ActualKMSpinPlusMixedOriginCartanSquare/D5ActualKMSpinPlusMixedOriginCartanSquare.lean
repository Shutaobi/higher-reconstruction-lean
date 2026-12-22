import D5ActualKMSpinPlusMixedWallCartanBase

/-! Both coefficient cuts of the original mixed ring preserve the
literal scalar Cartan-origin map already used on the original U/V legs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusMixedOriginFromK : K →+* ActualKMSpinPlusMixedOriginAmbient K :=
  (actualKMSpinPlusMixedOriginRead K).comp ((actualKMSpinPlusMixedAmbientCartan K).comp MvPolynomial.C)

theorem actualKMSpinPlusMixedOriginCartan_exact :
    (actualKMSpinPlusMixedOriginRead K).comp (actualKMSpinPlusMixedAmbientCartan K) =
      (actualKMSpinPlusMixedOriginFromK K).comp (MvPolynomial.eval (fun _ : Fin 5 => 0)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change actualKMSpinPlusMixedOriginFromK K a =
      actualKMSpinPlusMixedOriginFromK K (MvPolynomial.eval (fun _ : Fin 5 => 0) (MvPolynomial.C a))
    rw [MvPolynomial.eval_C]
  · intro j
    change actualKMSpinPlusMixedOriginRead K (actualKMSpinPlusMixedAmbientCartan K (MvPolynomial.X j)) =
      actualKMSpinPlusMixedOriginFromK K (MvPolynomial.eval (fun _ : Fin 5 => 0) (MvPolynomial.X j))
    rw [actualKMSpinPlusMixedAmbientCartan_X,actualKMSpinPlusMixedOriginRead_root,
      MvPolynomial.eval_X,map_zero]

theorem actualKMSpinPlusMixedWallToOrigin_onWallBase :
    (actualKMSpinPlusMixedWallToOrigin K).comp (actualKMSpinPlusMixedWallFromBase K) =
      (actualKMSpinPlusMixedOriginFromK K).comp (actualKMSpinPlusWallCartanOrigin K) := by
  apply RingHom.ext
  intro a
  obtain ⟨b,rfl⟩ := (show Function.Surjective (actualKMSpinPlusWallRead K) from
    Ideal.Quotient.mk_surjective) a
  change actualKMSpinPlusMixedWallToOrigin K (actualKMSpinPlusMixedWallFromBase K
    (actualKMSpinPlusWallRead K b)) =
      actualKMSpinPlusMixedOriginFromK K (MvPolynomial.eval (fun _ : Fin 5 => 0) b)
  rw [actualKMSpinPlusMixedWallFromBase_read,actualKMSpinPlusMixedWallToOrigin_read]
  exact RingHom.congr_fun (actualKMSpinPlusMixedOriginCartan_exact K) b

#print axioms actualKMSpinPlusMixedOriginCartan_exact
#print axioms actualKMSpinPlusMixedWallToOrigin_onWallBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
