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

open W4Universal UniversalResidual

variable (K : Type u) [Field K] [CharZero K]

local instance reciprocalGraphIdealRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalGraphIdealURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalGraphIdealVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)
local instance reciprocalGraphIdealDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

private def originalReciprocalUWireRawIdeal (f : Fin 4 → Bool) : Ideal (FirstRawReciprocalFourAmbient K) :=
  RingHom.ker (originalRawReciprocalUFrameDense K f)

private def originalReciprocalVWireRawIdeal (f : Fin 4 → Bool) : Ideal (FirstRawReciprocalFourAmbient K) :=
  RingHom.ker (originalRawReciprocalVFrameDense K f)

def originalFirstWireUReciprocalGraphIdeal (f : Fin 4 → Bool) :
    Ideal (FirstWireUReciprocalProduct K) :=
  (originalReciprocalUWireRawIdeal K f).map (originalRawFirstWireReciprocalProductToU K)

def originalFirstWireVReciprocalGraphIdeal (f : Fin 4 → Bool) :
    Ideal (FirstWireVReciprocalProduct K) :=
  (originalReciprocalVWireRawIdeal K f).map (originalRawFirstWireReciprocalProductToV K)

theorem originalFirstWireReciprocal_graph_ideal_map (f : Fin 4 → Bool) :
    (originalFirstWireUReciprocalGraphIdeal K f).map
        (MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom) =
      originalFirstWireVReciprocalGraphIdeal K f := by
  let e : FirstRawReciprocalFourAmbient K ≃+* FirstRawReciprocalFourAmbient K := firstRawReciprocalFourEquiv K
  let p : FirstRawReciprocalFourAmbient K →+* FirstWireUReciprocalProduct K := originalRawFirstWireReciprocalProductToU K
  let q : FirstRawReciprocalFourAmbient K →+* FirstWireVReciprocalProduct K := originalRawFirstWireReciprocalProductToV K
  let v : FirstWireUReciprocalProduct K →+* FirstWireVReciprocalProduct K :=
    MvPolynomial.map (actualFirstFullWireOverlapEquiv K).toRingHom
  let I : Ideal (FirstRawReciprocalFourAmbient K) := originalReciprocalUWireRawIdeal K f
  let J : Ideal (FirstRawReciprocalFourAmbient K) := originalReciprocalVWireRawIdeal K f
  have hk : J.comap e.toRingHom = I := originalRawReciprocalFourFrame_same_kernel K f
  have hs : q.comp e.toRingHom = v.comp p := originalRawFirstWire_reciprocal_product_square K
  exact @mapGraphIdeal_across_projection
    (FirstRawReciprocalFourAmbient K) (FirstWireUReciprocalProduct K) (FirstWireVReciprocalProduct K)
    (reciprocalGraphIdealRawRing K) (reciprocalGraphIdealURing K) (reciprocalGraphIdealVRing K) e p q v I J hk hs

#print axioms originalFirstWireReciprocal_graph_ideal_map

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
