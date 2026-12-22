import D5GeoKMUniversalSixthActualGraphRatios

/-! Scheme-theoretic affine kernel of the actual four regular sixth
projective readings. The old dense graph also requires the exact
old/new ratio comparison; the present statement gives the true graph
cut under restriction to the genuine dense V-open, not a claim about
all of original X_c or about a completed tensor preserving saturation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

/-- Establish this small quotient fact before instantiating the deep
original chart carrier and its exact four coordinates. -/
private theorem affine_eval_graph_ker {R : Type u} [CommRing R] (r : Fin 4 → R) :
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id R) r) =
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.X j - MvPolynomial.C (r j))) := by
  let e := MvPolynomial.eval₂Hom (RingHom.id R) r
  let I : Ideal (MvPolynomial (Fin 4) R) :=
    Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.X j - MvPolynomial.C (r j)))
  let q := Ideal.Quotient.mk I
  have ec (a : R) : e (MvPolynomial.C a) = a := MvPolynomial.eval₂Hom_C _ _ _
  have ex (j : Fin 4) : e (MvPolynomial.X j) = r j := MvPolynomial.eval₂Hom_X' _ _ _
  have hq : (q.comp MvPolynomial.C).comp e = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (MvPolynomial.C (e (MvPolynomial.C a))) = q (MvPolynomial.C a)
      rw [ec]
    · intro j
      change q (MvPolynomial.C (e (MvPolynomial.X j))) = q (MvPolynomial.X j)
      rw [ex]
      have hz : q (MvPolynomial.X j - MvPolynomial.C (r j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
      exact (sub_eq_zero.mp ((q.map_sub _ _).symm.trans hz)).symm
  change RingHom.ker e = I
  apply le_antisymm
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q a = 0
    have he := DFunLike.congr_fun hq a
    change q (MvPolynomial.C (e a)) = q a at he
    rw [← he, RingHom.mem_ker.mp ha, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub, ex, ec, sub_self]

abbrev UniversalSixthGraphAmbient := MvPolynomial (Fin 4) (OldUPrincipal K)

def universalSixthGraphRead : UniversalSixthGraphAmbient K →+* OldUPrincipal K :=
  MvPolynomial.eval₂Hom (RingHom.id _) (universalSixthGraphRatio K)

def universalSixthGraphIdeal : Ideal (UniversalSixthGraphAmbient K) :=
  Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.X j -
    MvPolynomial.C (universalSixthGraphRatio K j)))

theorem universalSixthGraphRead_C (a : OldUPrincipal K) :
    universalSixthGraphRead K (MvPolynomial.C a) = a := MvPolynomial.eval₂Hom_C _ _ _

theorem universalSixthGraphRead_X (j : Fin 4) :
    universalSixthGraphRead K (MvPolynomial.X j) = universalSixthGraphRatio K j :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem universalSixthGraphRead_surjective : Function.Surjective (universalSixthGraphRead K) :=
  fun a => ⟨MvPolynomial.C a, universalSixthGraphRead_C K a⟩

theorem universalSixthGraphKernel : RingHom.ker (universalSixthGraphRead K) = universalSixthGraphIdeal K :=
  affine_eval_graph_ker (universalSixthGraphRatio K)

def universalSixthGraphVRead : UniversalSixthGraphAmbient K →+* OldUPrincipalV K :=
  (oldUPrincipalVRead K).comp (universalSixthGraphRead K)

theorem universalSixthGraphVKernel :
    RingHom.ker (universalSixthGraphVRead K) = universalSixthGraphIdeal K := by
  rw [← universalSixthGraphKernel K]
  ext a
  change ((oldUPrincipalVRead K) (universalSixthGraphRead K a) = 0) ↔
    (universalSixthGraphRead K a = 0)
  constructor
  · intro h
    apply oldUPrincipalVRead_injective K
    rwa [map_zero]
  · intro h
    rw [h, map_zero]

#print axioms universalSixthGraphRead_C
#print axioms universalSixthGraphRead_X
#print axioms universalSixthGraphRead_surjective
#print axioms universalSixthGraphKernel
#print axioms universalSixthGraphVKernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
