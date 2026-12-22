import D5GeoKMOriginalFirstWireReciprocalProductKernel
import D5GeoKMUniversalOriginalRawReciprocalFourFrameKernel

/-! Across the original first-wire reciprocal open, transport the **actual**
four-ratio graph kernel into the smaller first-wire product on each side.
Taking its image and switching the first coordinate commute because the
same dense reads already commute in the uncut ambient. This does not
recompute schematic closure on a base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem mapGraphIdeal_across_projection {R P Q : Type u}
    [CommRing R] [CommRing P] [CommRing Q]
    (e : R ≃+* R) (p : R →+* P) (q : R →+* Q) (v : P →+* Q)
    (I J : Ideal R)
    (hk : J.comap e.toRingHom = I)
    (hs : q.comp e.toRingHom = v.comp p) :
    (I.map p).map v = J.map q := by
  have he : I.map e.toRingHom = J := by
    rw [← hk]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective J
  calc
    (I.map p).map v = I.map (v.comp p) := by rw [Ideal.map_map]
    _ = I.map (q.comp e.toRingHom) := by rw [hs]
    _ = (I.map e.toRingHom).map q := by rw [Ideal.map_map]
    _ = J.map q := congrArg (fun L : Ideal R => L.map q) he

variable (K : Type u) [Field K] [CharZero K]

def originalFirstWireUReciprocalGraphIdeal (f : Fin 4 → Bool) :
    Ideal (FirstWireUReciprocalProduct K) :=
  (RingHom.ker (originalRawReciprocalUFrameDense K f)).map (originalRawFirstWireReciprocalProductToU K)

def originalFirstWireVReciprocalGraphIdeal (f : Fin 4 → Bool) :
    Ideal (FirstWireVReciprocalProduct K) :=
  (RingHom.ker (originalRawReciprocalVFrameDense K f)).map (originalRawFirstWireReciprocalProductToV K)

theorem originalFirstWireReciprocal_graph_ideal_map (f : Fin 4 → Bool) :
    (originalFirstWireUReciprocalGraphIdeal K f).map
        (MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom) =
      originalFirstWireVReciprocalGraphIdeal K f :=
  mapGraphIdeal_across_projection
    (R := FirstRawReciprocalFourAmbient K)
    (P := FirstWireUReciprocalProduct K) (Q := FirstWireVReciprocalProduct K)
    (firstRawReciprocalFourEquiv K)
    (originalRawFirstWireReciprocalProductToU K)
    (originalRawFirstWireReciprocalProductToV K)
    (MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom)
    (RingHom.ker (originalRawReciprocalUFrameDense K f))
    (RingHom.ker (originalRawReciprocalVFrameDense K f))
    (originalRawReciprocalFourFrame_same_kernel K f)
    (originalRawFirstWire_reciprocal_product_square K)

#print axioms originalFirstWireReciprocal_graph_ideal_map

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
