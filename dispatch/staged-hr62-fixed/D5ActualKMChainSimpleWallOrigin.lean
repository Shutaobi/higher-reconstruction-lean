import D5ActualKMChainSimpleWallParameter

/-! The exact all-zero Cartan specialization of the same actual
adjacent simple-wall base. It kills the marked wall equation as a
ring-map identity, not merely on the reduced point-set. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open GenericDoubleRoot Weyl Singular HROriginalKMOriginalCartanBase HROriginalKMOriginalWireArcScalarSquare
universe u
variable (K : Type u) [Field K]

def actualKMChainWallCartanOrigin : OriginalParameters K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun _ : Fin 5 => 0)

private theorem actualKMChainWallCartanOrigin_kills (j : Fin 4) :
    actualKMChainSimpleWallIdeal K j ≤ RingHom.ker (actualKMChainWallCartanOrigin K) := by
  apply Ideal.span_le.mpr
  intro x hx
  have h : x = actualKMChainSimpleWallEquation K j := Set.mem_singleton_iff.mp hx
  subst x
  apply RingHom.mem_ker.mpr
  change (MvPolynomial.eval₂Hom (RingHom.id K) (fun _ : Fin 5 => 0))
      (MvPolynomial.X j.castSucc - MvPolynomial.X j.succ) = 0
  simp only [map_sub, MvPolynomial.eval₂Hom_X', sub_self]

def actualKMChainSimpleWallOrigin (j : Fin 4) :
    ActualKMChainSimpleWallBase K j →+* K :=
  Ideal.Quotient.lift (actualKMChainSimpleWallIdeal K j) (actualKMChainWallCartanOrigin K)
    (fun _ h => RingHom.mem_ker.mp (actualKMChainWallCartanOrigin_kills K j h))

theorem actualKMChainSimpleWallOrigin_mk (j : Fin 4) (x : OriginalParameters K) :
    actualKMChainSimpleWallOrigin K j (actualKMChainSimpleWallRead K j x) =
      actualKMChainWallCartanOrigin K x := by
  simp only [actualKMChainSimpleWallOrigin, actualKMChainSimpleWallRead, Ideal.Quotient.lift_mk]

theorem actualKMChainSimpleWallOrigin_C (j : Fin 4) (a : K) :
    actualKMChainSimpleWallOrigin K j (actualKMChainSimpleWallRead K j (MvPolynomial.C a)) = a :=
  (actualKMChainSimpleWallOrigin_mk K j _).trans (MvPolynomial.eval₂Hom_C _ _ _)

theorem actualKMChainSimpleWallOrigin_X (j : Fin 4) (a : Fin 5) :
    actualKMChainSimpleWallOrigin K j (actualKMChainSimpleWallRead K j (MvPolynomial.X a)) = 0 :=
  (actualKMChainSimpleWallOrigin_mk K j _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

#print axioms actualKMChainSimpleWallOrigin_mk
#print axioms actualKMChainSimpleWallOrigin_C
#print axioms actualKMChainSimpleWallOrigin_X
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
