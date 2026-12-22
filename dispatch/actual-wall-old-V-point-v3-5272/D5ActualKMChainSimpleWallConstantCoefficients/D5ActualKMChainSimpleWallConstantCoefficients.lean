import D5ActualKMChainSimpleWallParameter

/-! Any two readings that agree on the literal wall coefficient ring
agree on the entire image of the actual old Cartan read. The Laurent
coordinate may change between the two readings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
universe u v
variable (K : Type u) [Field K]

theorem actualKMChainSimpleWallCoeff_congr_constant {S : Type v} [CommRing S] (j : Fin 4)
    (f g : Polynomial (ActualKMChainSimpleWallBase K j) →+* S)
    (h : ∀ x, f (Polynomial.C x) = g (Polynomial.C x)) :
    f.comp (actualKMChainSimpleWallCoeff K j) = g.comp (actualKMChainSimpleWallCoeff K j) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, actualKMChainSimpleWallCoeff, MvPolynomial.eval₂Hom_C]
    exact h _
  · intro a
    simp only [RingHom.comp_apply, actualKMChainSimpleWallCoeff_X K j a]
    cases a with
    | none =>
        simp only [actualKMChainSimpleWallCartanVariable, map_neg]
        exact congrArg (fun x : S => -x) (h _)
    | some _ => exact h _

#print axioms actualKMChainSimpleWallCoeff_congr_constant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
