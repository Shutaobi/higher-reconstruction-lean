import HigherReconstruction.PeifferPSAdicKernel

/-! # Completion is complete for its extended ideal; transport along a ring isomorphism -/
noncomputable section
namespace HigherReconstruction.SeriesRing.Completion
open AdicCompletion
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

variable [IsNoetherianRing A]

theorem projections (n : ℕ) (x y : AdicCompletion I A) :
    x ≡ y [SMOD (extended I ^ n • ⊤ : Ideal (AdicCompletion I A))] ↔ x.val n = y.val n := by
  rw [SModEq.sub_mem,Algebra.id.smul_eq_mul,Ideal.mul_top,←ker_eq]
  change evalₐ I n (x-y)=0 ↔ _
  rw [map_sub,sub_eq_zero]
  have h : (I ^ n • ⊤ : Ideal A) = I ^ n := by ext; simp
  exact (Ideal.quotientEquivAlgOfEq A h).injective.eq_iff

theorem complete : IsAdicComplete (extended I) (AdicCompletion I A) where
  haus' x hx := AdicCompletion.ext fun n => (projections I n x 0).mp (hx n)
  prec' f hf := by
    let z : AdicCompletion I A :=
      ⟨fun n => (f n).val n,by
        intro m n hmn
        change transitionMap I A hmn ((f n).val n) = (f m).val m
        exact ((f n).property hmn).trans ((projections I m _ _).mp (hf hmn)).symm⟩
    exact ⟨z,fun n => (projections I n _ _).mpr rfl⟩

section
variable {B : Type u} [CommRing B]
omit [IsNoetherianRing A]

theorem reflects (e : A ≃+* B) (n : ℕ) (x y : A) :
    e x ≡ e y [SMOD ((I.map e)^n • ⊤ : Ideal B)] ↔
    x ≡ y [SMOD (I^n • ⊤ : Ideal A)] := by
  rw [SModEq.sub_mem,SModEq.sub_mem,Algebra.id.smul_eq_mul,Algebra.id.smul_eq_mul,
    Ideal.mul_top,Ideal.mul_top,←Ideal.map_pow,←map_sub,
    Ideal.mem_map_iff_of_surjective e e.surjective]
  exact ⟨fun ⟨_,h,g⟩ => e.injective g ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem transport (e : A ≃+* B) (c : IsAdicComplete I A) :
    IsAdicComplete (I.map e) B where
  haus' := by
    intro z hz
    obtain ⟨x,rfl⟩ := e.surjective z
    have h : x=0 := c.haus' x (fun n => (reflects I e n _ _).mp (by rw [_root_.map_zero];exact hz n))
    rw [h,_root_.map_zero]
  prec' f hf := by
    choose g hg using fun i => e.surjective (f i)
    obtain ⟨x,hx⟩ := c.prec' g (fun {m n} h => (reflects I e m _ _).mp (by rw [hg,hg];exact hf h))
    exact ⟨e x,fun n => by rw [←hg n];exact (reflects I e n _ _).mpr (hx n)⟩

end
#print axioms complete
#print axioms transport
end HigherReconstruction.SeriesRing.Completion

