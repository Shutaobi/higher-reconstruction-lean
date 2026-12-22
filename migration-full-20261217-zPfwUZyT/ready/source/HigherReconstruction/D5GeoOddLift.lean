import HigherReconstruction.D5GeoOddShifted

/-!
Any compatible lift gives this same marked isomorphism. The map respects
the entire hypersurface action, not just the scalar field, hence identifies
the two finite-length parts.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 260000

theorem via_eq {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    {a b : Module.End R X} (h : ViaFree (a-b)) :
    Ideal.Quotient.mk (freeIdeal R X) a=Ideal.Quotient.mk (freeIdeal R X) b := by
  rw [←sub_eq_zero,←map_sub,stable_zero]
  exact h

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]
variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

variable [IsScalarTower K S R]
open Through

omit [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]
    [IsScalarTower K S R] in
theorem shift_unique {g g' : Module.End R (Fin n → R)} {a a' : Module.End R U.syz}
    (e : U.cover.p.comp g=U.cover.p.comp g')
    (left : g.comp U.cover.i=U.cover.i.comp a) (right : g'.comp U.cover.i=U.cover.i.comp a') :
    Ideal.Quotient.mk (freeIdeal R U.syz) a = Ideal.Quotient.mk (freeIdeal R U.syz) a' := by
  obtain ⟨t,ht⟩ := U.syz_unique e left right
  apply via_eq
  exact ⟨Fin n → R,inferInstance,inferInstance,inferInstance,inferInstance,
    U.cover.i,t,LinearMap.congr_fun ht⟩

theorem shift_lift (a : Module.End R M)
    (g : Module.End R (Fin n → R)) (r : Module.End R U.syz)
    (proj : U.cover.p.comp g=a.comp U.cover.p) (inc : g.comp U.cover.i=U.cover.i.comp r) :
    U.shift K (Ideal.Quotient.mk (freeIdeal R M) a) =
      Ideal.Quotient.mk (freeIdeal R U.syz) r := by
  obtain ⟨z,rfl⟩ := U.full K a
  obtain ⟨g',e,d⟩ := U.syz_lift z
  exact (U.shift_apply z).trans (U.shift_unique (e.trans proj.symm) d inc)

theorem shift_scalar (c : R) :
    U.shift K (algebraMap R (Stable R M) c) =
      algebraMap R (Stable R U.syz) c := by
  exact U.shift_lift (K:=K) (algebraMap R (Module.End R M) c)
    (algebraMap R (Module.End R (Fin n → R)) c)
    (algebraMap R (Module.End R U.syz) c)
    (LinearMap.ext fun v => U.cover.p.map_smul c v)
    (LinearMap.ext fun w => (U.cover.i.map_smul c w).symm)

theorem shift_smul (c : R) (x : Stable R M) :
    U.shift K (c • x)=c • U.shift K x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,U.shift_scalar]

theorem shift_torsion (I : Ideal R) (x : Stable R M) :
    (∃ n : ℕ, ∀ c ∈ I ^ n, c • U.shift K x=0) ↔
      ∃ n : ℕ, ∀ c ∈ I ^ n, c • x=0 := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,fun c hc => (U.shift K).injective ?_⟩
    rw [U.shift_smul,hj c hc,map_zero]
  · rintro ⟨j,hj⟩
    exact ⟨j,fun c hc => by rw [←U.shift_smul,hj c hc,map_zero]⟩


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
