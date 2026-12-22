import D5GeoKMUniversalFirstActualWholeVDenseBPv
import D5GeoKMUniversalFirstActualVWholeBClosure
import D5GeoKMUniversalOriginalVFrameCutCover

/-! The arbitrary original v-frame graph can be cut directly in the
original two-stage projective affine ambient. Its polynomial
coefficients are the actual raw first-v presentation, and its dense
read is on the genuine B·P_v. The resulting kernel cut is equivalent
to the normalized original v-frame, with the literal base and second
projective coordinates retained. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u

private theorem compositeCut_kernel
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (i : C →+* D) (hi : Function.Injective i) :
    RingHom.ker (i.comp (g.comp f)) =
      RingHom.ker ((Ideal.Quotient.mk (RingHom.ker g)).comp f) := by
  rw [RingHom.ker_comp_of_injective _ hi, ← RingHom.comap_ker g f,
    ← RingHom.comap_ker (Ideal.Quotient.mk (RingHom.ker g)) f, Ideal.mk_ker]

private def compositeCut_equiv
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (i : C →+* D) (hf : Function.Surjective f) (hi : Function.Injective i) :
    A ⧸ RingHom.ker (i.comp (g.comp f)) ≃+* B ⧸ RingHom.ker g :=
  (Ideal.quotEquivOfEq (compositeCut_kernel f g i hi)).trans
    (((Ideal.Quotient.mk (RingHom.ker g)).comp f).quotientKerEquivOfSurjective
      ((Ideal.Quotient.mk_surjective (I := RingHom.ker g)).comp hf))

private theorem compositeCut_equiv_mk
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (i : C →+* D) (hf : Function.Surjective f) (hi : Function.Injective i)
    (x : A) :
    compositeCut_equiv f g i hf hi (Ideal.Quotient.mk (RingHom.ker (i.comp (g.comp f))) x) =
      Ideal.Quotient.mk (RingHom.ker g) (f x) := by
  rw [compositeCut_equiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.comp_apply]

variable (K : Type u) [Field K] [CharZero K]

abbrev FirstVRawResidualAmbient := MvPolynomial (Fin 4) (FirstUProduct K)

local instance firstVRawResidualAmbientRing : CommRing (FirstVRawResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def firstVRawResidualAmbientMap : FirstVRawResidualAmbient K →+* ResidualAmbient K :=
  MvPolynomial.map (firstVRawToOldV K)

private theorem firstVRawResidualAmbientMap_surjective : Function.Surjective (firstVRawResidualAmbientMap K) :=
  MvPolynomial.map_surjective (firstVRawToChart_surjective K)

def firstVRawResidualBPvRead (frame : Fin 4 → Bool) : FirstVRawResidualAmbient K →+* ActualFirstVOldBPv K :=
  (actualFirstVOldBPvRead K).comp ((actualOriginalVFrameRead K frame).comp (firstVRawResidualAmbientMap K))

abbrev FirstVRawResidualFrameCut (frame : Fin 4 → Bool) :=
  FirstVRawResidualAmbient K ⧸ RingHom.ker (firstVRawResidualBPvRead K frame)

theorem firstVRawResidualBPv_kernel (frame : Fin 4 → Bool) :
    RingHom.ker (firstVRawResidualBPvRead K frame) =
      Ideal.comap (firstVRawResidualAmbientMap K) (RingHom.ker (actualOriginalVFrameRead K frame)) := by
  rw [firstVRawResidualBPvRead, RingHom.ker_comp_of_injective _ (actualFirstVOldBPvRead_injective K),
    RingHom.comap_ker]

def firstVRawResidualFrameClosureEquiv (frame : Fin 4 → Bool) :
    FirstVRawResidualFrameCut K frame ≃+* ActualOriginalVFrameCut K frame :=
  compositeCut_equiv (firstVRawResidualAmbientMap K) (actualOriginalVFrameRead K frame)
    (actualFirstVOldBPvRead K) (firstVRawResidualAmbientMap_surjective K) (actualFirstVOldBPvRead_injective K)

theorem firstVRawResidualFrameClosure_C (frame : Fin 4 → Bool) (x : FirstUProduct K) :
    firstVRawResidualFrameClosureEquiv K frame
        (Ideal.Quotient.mk (RingHom.ker (firstVRawResidualBPvRead K frame)) (MvPolynomial.C x)) =
      Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (MvPolynomial.C (firstVRawToOldV K x)) := by
  have h := compositeCut_equiv_mk (firstVRawResidualAmbientMap K) (actualOriginalVFrameRead K frame)
    (actualFirstVOldBPvRead K) (firstVRawResidualAmbientMap_surjective K) (actualFirstVOldBPvRead_injective K)
    (MvPolynomial.C x)
  change _ = Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
    (MvPolynomial.map (firstVRawToOldV K) (MvPolynomial.C x)) at h
  rwa [MvPolynomial.map_C] at h

theorem firstVRawResidualFrameClosure_X (frame : Fin 4 → Bool) (j : Fin 4) :
    firstVRawResidualFrameClosureEquiv K frame
        (Ideal.Quotient.mk (RingHom.ker (firstVRawResidualBPvRead K frame)) (MvPolynomial.X j)) =
      Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) (MvPolynomial.X j) := by
  have h := compositeCut_equiv_mk (firstVRawResidualAmbientMap K) (actualOriginalVFrameRead K frame)
    (actualFirstVOldBPvRead K) (firstVRawResidualAmbientMap_surjective K) (actualFirstVOldBPvRead_injective K)
    (MvPolynomial.X j)
  change _ = Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
    (MvPolynomial.map (firstVRawToOldV K) (MvPolynomial.X j)) at h
  rwa [MvPolynomial.map_X] at h

#print axioms firstVRawResidualBPv_kernel
#print axioms firstVRawResidualFrameClosureEquiv
#print axioms firstVRawResidualFrameClosure_C
#print axioms firstVRawResidualFrameClosure_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
