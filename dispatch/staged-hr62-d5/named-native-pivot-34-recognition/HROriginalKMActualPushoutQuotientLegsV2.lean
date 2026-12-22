import HROriginalKMCommRingCatSurjPushoutKernel

/-! Identify a given ring pushout with the quotient by the extended
ideal. The two projection reads are stated separately, including the
old-ring leg obtained from its original quotient, not chosen through
the resulting equivalence. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutQuotientKernel
universe u
variable {P A B Q : CommRingCat.{u}} (f : P ⟶ A) (s : P ⟶ B) (a : A ⟶ Q) (b : B ⟶ Q)

abbrev extendedKernel : Ideal B := (RingHom.ker f.hom).map s.hom

def extendOldRingRead (hf : Function.Surjective f.hom) : A →+* B ⧸ extendedKernel f s :=
  (Ideal.Quotient.lift (RingHom.ker f.hom)
    ((Ideal.Quotient.mk (extendedKernel f s)).comp s.hom)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem s.hom hx))).comp
    (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom

theorem extendOldRingRead_on_origin (hf : Function.Surjective f.hom) (x : P) :
    extendOldRingRead f s hf (f.hom x) = Ideal.Quotient.mk (extendedKernel f s) (s.hom x) := by
  let e := RingHom.quotientKerEquivOfSurjective hf
  have he : e.symm (f.hom x) = Ideal.Quotient.mk (RingHom.ker f.hom) x := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk hf x).symm
  have he' : (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom (f.hom x) =
      Ideal.Quotient.mk (RingHom.ker f.hom) x := he
  simp only [extendOldRingRead, RingHom.comp_apply, he', Ideal.Quotient.lift_mk]

private theorem sameIdealEquiv_mk {R : Type u} [CommRing R] {I J : Ideal R}
    (h : I = J) (x : R) :
    Ideal.quotEquivOfEq h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  cases h
  rfl

def extendedKernelEquiv (hk : RingHom.ker b.hom = extendedKernel f s)
    (hb : Function.Surjective b.hom) : B ⧸ extendedKernel f s ≃+* Q :=
  (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hb)

theorem extendedKernelEquiv_ambient (hk : RingHom.ker b.hom = extendedKernel f s)
    (hb : Function.Surjective b.hom) (x : B) :
    extendedKernelEquiv f s b hk hb (Ideal.Quotient.mk (extendedKernel f s) x) = b.hom x := by
  unfold extendedKernelEquiv
  rw [RingEquiv.trans_apply, sameIdealEquiv_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk hb x

theorem extendedKernelEquiv_old (hp : IsPushout f s a b)
    (hk : RingHom.ker b.hom = extendedKernel f s) (hb : Function.Surjective b.hom)
    (hf : Function.Surjective f.hom) :
    (extendedKernelEquiv f s b hk hb).toRingHom.comp (extendOldRingRead f s hf) = a.hom := by
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  change extendedKernelEquiv f s b hk hb (extendOldRingRead f s hf (f.hom x)) = a.hom (f.hom x)
  rw [extendOldRingRead_on_origin, extendedKernelEquiv_ambient]
  exact (congrArg (fun z : P ⟶ Q => z.hom x) hp.w).symm

#print axioms extendOldRingRead_on_origin
#print axioms extendedKernelEquiv_ambient
#print axioms extendedKernelEquiv_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutQuotientKernel
