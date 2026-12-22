import D5GeoKMUniversalResidualPivot

/-! Read the already checked elimination on its actual quotient map.
The original B variables are the Cartan coordinates some j; the
eliminated none coordinate is a different variable. This is an
extension of the imported map, not a reconstruction of an isomorphism. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
universe u
variable (K : Type u) [CommRing K]

private def declaredCartanRead (r : Fin 5) : Option (Fin 5) → EFree K
  | none => MvPolynomial.X (.inr false) * MvPolynomial.X (.inr true) - MvPolynomial.X (.inl r)
  | some j => MvPolynomial.X (.inl j)

private def declaredRawRead (r : Fin 5) : PivotPoly K →+* EFree K :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom MvPolynomial.C (declaredCartanRead K r))
    (fun b : Bool => MvPolynomial.X (.inr b))

theorem universalResidualElim_reads_originalSome (r j : Fin 5) :
    universal_residual_eliminate_U K r (eAtCoeff K r (MvPolynomial.X (some j))) =
      MvPolynomial.X (.inl j) := by
  change declaredRawRead K r (MvPolynomial.C (MvPolynomial.X (some j))) = _
  simp only [declaredRawRead, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', declaredCartanRead]

theorem universalResidualElim_reads_originalConstant (r : Fin 5) (k : K) :
    universal_residual_eliminate_U K r (eAtCoeff K r (MvPolynomial.C k)) = MvPolynomial.C k := by
  change declaredRawRead K r (MvPolynomial.C (MvPolynomial.C k)) = _
  simp only [declaredRawRead, MvPolynomial.eval₂Hom_C]

#print axioms universalResidualElim_reads_originalSome
#print axioms universalResidualElim_reads_originalConstant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
