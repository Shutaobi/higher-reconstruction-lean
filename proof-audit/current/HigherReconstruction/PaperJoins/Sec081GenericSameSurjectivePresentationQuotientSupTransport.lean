import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A surjective presentation transports an intersection defined by
two quotient ideals to the sum of their exact preimage ideals.
The resulting ring equivalence reads the original polynomial class
through the same surjective presentation. -/
noncomputable section
namespace HigherReconstruction.PresentationIntersection
universe u v
set_option autoImplicit false
variable {A : Type u} {R : Type v} [CommRing A] [CommRing R]

theorem comap_sup_of_same_surjective_presentation81
    (P : A →+* R) (hP : Function.Surjective P) (I J : Ideal R) :
    (I ⊔ J).comap P = I.comap P ⊔ J.comap P := by
  apply le_antisymm
  · intro z hz
    change P z ∈ I ⊔ J at hz
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hz
    obtain ⟨v,hv⟩ := hP y
    have hvJ : v ∈ J.comap P := by
      change P v ∈ J
      rwa [hv]
    have hzI : z-v ∈ I.comap P := by
      change P (z-v) ∈ I
      rw [map_sub,hv,← hxy,add_sub_cancel_right]
      exact hx
    exact Submodule.mem_sup.mpr ⟨z-v,hzI,v,hvJ,sub_add_cancel z v⟩
  · exact Ideal.le_comap_sup P

theorem quotient_sup_from_same_surjective_presentation81
    (P : A →+* R) (hP : Function.Surjective P) (I J : Ideal R) :
    ∃ E : A ⧸ (I.comap P ⊔ J.comap P) ≃+* R ⧸ (I ⊔ J),
      ∀ z : A, E (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (P z) := by
  let q : A →+* R ⧸ (I ⊔ J) := (Ideal.Quotient.mk (I ⊔ J)).comp P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective.comp hP
  have hker : RingHom.ker q = I.comap P ⊔ J.comap P := by
    rw [← comap_sup_of_same_surjective_presentation81 P hP I J]
    ext z
    change Ideal.Quotient.mk (I ⊔ J) (P z) = 0 ↔ P z ∈ I ⊔ J
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hq),?_⟩
  intro z
  change RingHom.quotientKerEquivOfSurjective hq (Ideal.Quotient.mk _ z) = q z
  exact RingHom.quotientKerEquivOfSurjective_apply_mk hq z

#print axioms comap_sup_of_same_surjective_presentation81
#print axioms quotient_sup_from_same_surjective_presentation81
end HigherReconstruction.PresentationIntersection
end
