import HROriginalKMNativeSpecPushout
import D5ActualWholeCentralOriginalCartan

/-! The zero of the original marked Cartan gives the literal
Wire quotient by its five original parameters. Its ring square
and the same affine scheme square have their actual universal
properties, not just the same coordinate values. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K]

def originalWireCartanAtom (j : Fin 5) : HROriginalWireBase.Surface K :=
  originalBToSurface K (MvPolynomial.X j)

def originalWireZeroCartanIdeal : Ideal (HROriginalWireBase.Surface K) :=
  Ideal.span (Set.range (originalWireCartanAtom K))

abbrev OriginalWireZeroCartanRing := HROriginalWireBase.Surface K ⧸ originalWireZeroCartanIdeal K

def originalWireZeroCartanQuotient : HROriginalWireBase.Surface K →+* OriginalWireZeroCartanRing K :=
  Ideal.Quotient.mk (originalWireZeroCartanIdeal K)

theorem originalWireZeroCartanQuotient_kills (j : Fin 5) :
    originalWireZeroCartanQuotient K (originalWireCartanAtom K j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))

def originalWireZeroCartanConstant : K →+* OriginalWireZeroCartanRing K :=
  ((originalWireZeroCartanQuotient K).comp (originalBToSurface K)).comp MvPolynomial.C

private theorem originalWireZeroCartan_square :
    CommRingCat.ofHom (originalCartanOrigin K) ≫ CommRingCat.ofHom (originalWireZeroCartanConstant K) =
      CommRingCat.ofHom (originalBToSurface K) ≫ CommRingCat.ofHom (originalWireZeroCartanQuotient K) := by
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro k
    change originalWireZeroCartanConstant K (originalCartanOrigin K (MvPolynomial.C k)) =
      originalWireZeroCartanQuotient K (originalBToSurface K (MvPolynomial.C k))
    simp only [originalCartanOrigin, originalWireZeroCartanConstant, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, RingHom.id_apply]
  · intro j
    change originalWireZeroCartanConstant K (originalCartanOrigin K (MvPolynomial.X j)) =
      originalWireZeroCartanQuotient K (originalWireCartanAtom K j)
    simp only [originalCartanOrigin, MvPolynomial.eval₂Hom_X', map_zero, originalWireZeroCartanQuotient_kills]

private def originalWireZeroCartan_desc
    (s : PushoutCocone (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (originalBToSurface K))) :
    OriginalWireZeroCartanRing K →+* s.pt := by
  refine Ideal.Quotient.lift (originalWireZeroCartanIdeal K) s.inr.hom ?_
  have hk : originalWireZeroCartanIdeal K ≤ RingHom.ker s.inr.hom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply RingHom.mem_ker.mpr
    have hc := congrArg (fun f : CommRingCat.of (OriginalParameters K) ⟶ s.pt => f.hom (MvPolynomial.X j)) s.condition
    change s.inl.hom (originalCartanOrigin K (MvPolynomial.X j)) =
      s.inr.hom (originalWireCartanAtom K j) at hc
    simpa only [originalCartanOrigin, MvPolynomial.eval₂Hom_X', map_zero] using hc.symm
  exact fun x hx => hk hx

theorem originalWireZeroCartan_isPushout :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K)) (CommRingCat.ofHom (originalBToSurface K))
      (CommRingCat.ofHom (originalWireZeroCartanConstant K)) (CommRingCat.ofHom (originalWireZeroCartanQuotient K)) := by
  let w := originalWireZeroCartan_square K
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s => CommRingCat.ofHom (originalWireZeroCartan_desc K s))
    ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    change s.inr.hom (originalBToSurface K (MvPolynomial.C k)) = s.inl.hom k
    have h := congrArg (fun f : CommRingCat.of (OriginalParameters K) ⟶ s.pt => f.hom (MvPolynomial.C k)) s.condition
    change s.inl.hom (originalCartanOrigin K (MvPolynomial.C k)) =
      s.inr.hom (originalBToSurface K (MvPolynomial.C k)) at h
    simpa only [originalCartanOrigin, MvPolynomial.eval₂Hom_C, RingHom.id_apply] using h.symm
  · intro s
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun _ => rfl)
  · intro s t _ ht
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun f : CommRingCat.of (HROriginalWireBase.Surface K) ⟶ s.pt => f.hom a) ht

theorem originalWireZeroCartan_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (originalWireZeroCartanQuotient K)))
      (Spec.map (CommRingCat.ofHom (originalWireZeroCartanConstant K)))
      (Spec.map (CommRingCat.ofHom (originalBToSurface K)))
      (Spec.map (CommRingCat.ofHom (originalCartanOrigin K))) :=
  nativeSpec_of_ring_pushout (originalWireZeroCartan_isPushout K)

#print axioms originalWireZeroCartanQuotient_kills
#print axioms originalWireZeroCartan_isPushout
#print axioms originalWireZeroCartan_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
