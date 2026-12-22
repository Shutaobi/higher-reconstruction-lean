import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual affine closed-fiber quotient is the ring pushout
by the exact given ideal. This is internal algebra, not a theorem
that scheme-theoretic closure commutes with arbitrary base change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
universe u
variable {R A : Type u} [CommRing R] [CommRing A]

def nativeActualClosedFibre_fromBase (q : R →+* A) (I : Ideal R) :
    (R ⧸ I) →+* (A ⧸ Ideal.map q I) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map q I)).comp q) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem q hx))

theorem nativeActualClosedFibre_fromBase_reads (q : R →+* A) (I : Ideal R) (x : R) :
    nativeActualClosedFibre_fromBase q I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (Ideal.map q I) (q x) := rfl

theorem nativeActualClosedFibre_ringIsPushout (q : R →+* A) (I : Ideal R) :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.map q I)))
      (CommRingCat.ofHom (nativeActualClosedFibre_fromBase q I)) := by
  let J := Ideal.map q I
  refine { w := ?_, isColimit' := ?_ }
  · ext x
    exact (nativeActualClosedFibre_fromBase_reads q I x).symm
  · refine ⟨PushoutCocone.isColimitAux' _ (fun t => ?_)⟩
    have h (x : R) : t.inl.hom (q x) = t.inr.hom (Ideal.Quotient.mk I x) :=
      DFunLike.congr_fun (congrArg (fun z => z.hom) t.condition) x
    have memKer : J ≤ RingHom.ker t.inl.hom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change t.inl.hom (q x) = 0
      rw [h, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    let v : (A ⧸ J) →+* t.pt := Ideal.Quotient.lift J t.inl.hom
      (fun x hx => RingHom.mem_ker.mp (memKer hx))
    have vRead (x : A) : v (Ideal.Quotient.mk J x) = t.inl.hom x := rfl
    refine ⟨CommRingCat.ofHom v, ?_, ?_, ?_⟩
    · ext x
      exact vRead x
    · apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro x
      change v (nativeActualClosedFibre_fromBase q I (Ideal.Quotient.mk I x)) =
        t.inr.hom (Ideal.Quotient.mk I x)
      rw [nativeActualClosedFibre_fromBase_reads, vRead]
      exact h x
    · intro m hm _
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro x
      change m.hom (Ideal.Quotient.mk J x) = v (Ideal.Quotient.mk J x)
      exact (DFunLike.congr_fun (congrArg (fun z => z.hom) hm) x).trans (vRead x).symm

#print axioms nativeActualClosedFibre_fromBase_reads
#print axioms nativeActualClosedFibre_ringIsPushout
end HigherReconstruction.D5ActualAffine
end
