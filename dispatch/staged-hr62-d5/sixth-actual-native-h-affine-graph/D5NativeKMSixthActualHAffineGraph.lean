import D5NativeKMSixthActualHAffineRatios

/-! Scheme-graph relations in the chosen affine chart of the original
projective product over D(P_u H). The actual evaluation quotient is
isomorphic to the base, with its original coefficient arrow. This
identifies the closed graph in this affine chart only. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra

open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev NativeSixthHGraphAmbient := MvPolynomial (Fin 4) (NativeSixthHPrincipalRing c i)

def nativeSixthHGraphRead : NativeSixthHGraphAmbient c i →+* NativeSixthHPrincipalRing c i :=
  MvPolynomial.eval₂Hom (RingHom.id _) (nativeSixthHAffineRatio c i)

theorem nativeSixthHGraphRead_C (a : NativeSixthHPrincipalRing c i) :
    nativeSixthHGraphRead c i (MvPolynomial.C a) = a := by
  rw [nativeSixthHGraphRead, MvPolynomial.eval₂Hom_C, RingHom.id_apply]

theorem nativeSixthHGraphRead_X (j : Fin 4) :
    nativeSixthHGraphRead c i (MvPolynomial.X j) = nativeSixthHAffineRatio c i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

def nativeSixthHGraphIdeal : Ideal (NativeSixthHGraphAmbient c i) :=
  Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.X j -
    MvPolynomial.C (nativeSixthHAffineRatio c i j)))

abbrev NativeSixthHGraph := NativeSixthHGraphAmbient c i ⧸ nativeSixthHGraphIdeal c i

private theorem nativeSixthHGraphIdeal_le_ker :
    nativeSixthHGraphIdeal c i ≤ RingHom.ker (nativeSixthHGraphRead c i) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply RingHom.mem_ker.mpr
  rw [map_sub, nativeSixthHGraphRead_C, nativeSixthHGraphRead_X, sub_self]

def nativeSixthHGraphToBase : NativeSixthHGraph c i →+* NativeSixthHPrincipalRing c i :=
  Ideal.Quotient.lift (nativeSixthHGraphIdeal c i) (nativeSixthHGraphRead c i)
    (fun _ h => RingHom.mem_ker.mp (nativeSixthHGraphIdeal_le_ker c i h))

def nativeSixthHGraphFromBase : NativeSixthHPrincipalRing c i →+* NativeSixthHGraph c i :=
  (Ideal.Quotient.mk (nativeSixthHGraphIdeal c i)).comp MvPolynomial.C

theorem nativeSixthHGraphToBase_mk (p : NativeSixthHGraphAmbient c i) :
    nativeSixthHGraphToBase c i (Ideal.Quotient.mk (nativeSixthHGraphIdeal c i) p) =
      nativeSixthHGraphRead c i p :=
  Ideal.Quotient.lift_mk _ _ _

theorem nativeSixthHGraphToBase_fromBase :
    (nativeSixthHGraphToBase c i).comp (nativeSixthHGraphFromBase c i) =
      RingHom.id (NativeSixthHPrincipalRing c i) := by
  apply RingHom.ext
  intro a
  change nativeSixthHGraphToBase c i (Ideal.Quotient.mk (nativeSixthHGraphIdeal c i)
      (MvPolynomial.C a)) = a
  rw [nativeSixthHGraphToBase_mk, nativeSixthHGraphRead_C]

theorem nativeSixthHGraphFromBase_toBase :
    (nativeSixthHGraphFromBase c i).comp (nativeSixthHGraphToBase c i) =
      RingHom.id (NativeSixthHGraph c i) := by
  let q := Ideal.Quotient.mk (nativeSixthHGraphIdeal c i)
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change q (MvPolynomial.C (nativeSixthHGraphToBase c i (q (MvPolynomial.C a)))) =
      q (MvPolynomial.C a)
    rw [nativeSixthHGraphToBase_mk, nativeSixthHGraphRead_C]
  · intro j
    change q (MvPolynomial.C (nativeSixthHGraphToBase c i (q (MvPolynomial.X j)))) =
      q (MvPolynomial.X j)
    rw [nativeSixthHGraphToBase_mk, nativeSixthHGraphRead_X]
    have hz : q (MvPolynomial.X j - MvPolynomial.C (nativeSixthHAffineRatio c i j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    exact (sub_eq_zero.mp ((q.map_sub _ _).symm.trans hz)).symm

def nativeSixthHGraphEquiv : NativeSixthHGraph c i ≃+* NativeSixthHPrincipalRing c i :=
  RingEquiv.ofRingHom (nativeSixthHGraphToBase c i) (nativeSixthHGraphFromBase c i)
    (nativeSixthHGraphToBase_fromBase c i) (nativeSixthHGraphFromBase_toBase c i)

theorem nativeSixthHGraph_ker :
    RingHom.ker (nativeSixthHGraphRead c i) = nativeSixthHGraphIdeal c i := by
  apply le_antisymm _ (nativeSixthHGraphIdeal_le_ker c i)
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h0 : nativeSixthHGraphEquiv c i (Ideal.Quotient.mk (nativeSixthHGraphIdeal c i) p) =
      nativeSixthHGraphEquiv c i 0 := by
    change nativeSixthHGraphToBase c i (Ideal.Quotient.mk (nativeSixthHGraphIdeal c i) p) =
      nativeSixthHGraphToBase c i 0
    rw [nativeSixthHGraphToBase_mk, map_zero]
    exact RingHom.mem_ker.mp hp
  exact (nativeSixthHGraphEquiv c i).injective h0

#print axioms nativeSixthHGraphRead_C
#print axioms nativeSixthHGraphRead_X
#print axioms nativeSixthHGraphToBase_fromBase
#print axioms nativeSixthHGraphFromBase_toBase
#print axioms nativeSixthHGraphEquiv
#print axioms nativeSixthHGraph_ker

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
