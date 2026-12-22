import D5GeoKMOriginalRawRingPushoutWitness
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A true base change of a surjective ring read transports its old
defining ideal by extension. The proof uses the actual commutative
ring pushout and the old quotient universal property; it never assumes
flatness or replaces the target by an independently chosen kernel cut. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutQuotientKernel
universe u
variable {R A B Q : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing Q]
variable {f : R →+* A} {s : R →+* B} {a : A →+* Q} {b : B →+* Q}

theorem pushoutSurjectiveOld_kernel
    (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom s) (CommRingCat.ofHom a) (CommRingCat.ofHom b))
    (hf : Function.Surjective f) :
    RingHom.ker b = (RingHom.ker f).map s := by
  apply le_antisymm
  · let I := (RingHom.ker f).map s
    let t : B →+* B ⧸ I := Ideal.Quotient.mk I
    have hz : ∀ x ∈ RingHom.ker f, (t.comp s) x = 0 := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem s hx)
    let e : R ⧸ RingHom.ker f ≃+* A := RingHom.quotientKerEquivOfSurjective hf
    let g : A →+* B ⧸ I := (Ideal.Quotient.lift (RingHom.ker f) (t.comp s) hz).comp e.symm.toRingHom
    have hg : g.comp f = t.comp s := by
      apply RingHom.ext
      intro x
      have hx : e.symm (f x) = Ideal.Quotient.mk (RingHom.ker f) x := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        exact (RingHom.quotientKerEquivOfSurjective_apply_mk hf x).symm
      change Ideal.Quotient.lift (RingHom.ker f) (t.comp s) hz (e.symm (f x)) = t (s x)
      rw [hx, Ideal.Quotient.lift_mk]
      rfl
    have hcat : CommRingCat.ofHom f ≫ CommRingCat.ofHom g = CommRingCat.ofHom s ≫ CommRingCat.ofHom t :=
      CommRingCat.hom_ext hg
    let k : CommRingCat.of Q ⟶ CommRingCat.of (B ⧸ I) :=
      P.desc (CommRingCat.ofHom g) (CommRingCat.ofHom t) hcat
    have hk : k.hom.comp b = t :=
      congrArg (fun m : CommRingCat.of B ⟶ CommRingCat.of (B ⧸ I) => m.hom)
        (P.inr_desc (CommRingCat.ofHom g) (CommRingCat.ofHom t) hcat)
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change t x = 0
    rw [← DFunLike.congr_fun hk x]
    change k.hom (b x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change s x ∈ RingHom.ker b
    apply RingHom.mem_ker.mpr
    have h := congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of Q => k.hom x) P.w
    change a (f x) = b (s x) at h
    rw [← h, RingHom.mem_ker.mp hx, map_zero]

#print axioms pushoutSurjectiveOld_kernel
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutQuotientKernel
