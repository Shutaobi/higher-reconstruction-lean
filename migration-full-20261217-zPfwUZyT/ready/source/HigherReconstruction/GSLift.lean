import HigherReconstruction.GSFrame

/-!
# Every honest endomorphism lifts to a commuting free pair
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000



namespace Frame
variable (U : Frame F M) [Algebra K S]

theorem full (K : Type u) [Field K] [Algebra K S] (a : Module.End R M) :
    ∃ z : F.ZE K, U.act z = a := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property U.e.p
      ((a.restrictScalars S).comp U.e.p) U.e.onto
  have eq (v : Fin n → S) : U.e.p (b v) = a (U.e.p v) := LinearMap.congr_fun hb v
  obtain ⟨c,hc⟩ := U.e.factor (b.comp U.e.i) (fun x => by
    rw [LinearMap.comp_apply,eq,U.e.zero,map_zero])
  have h₁ (x : Fin m → S) : F.d₁ (c x) = b (F.d₁ x) := by
    rw [U.first]
    exact hc x
  have h₀ (v : Fin n → S) : F.d₀ (b v) = c (F.d₀ v) := by
    apply F.d₁_inj h.reg
    rw [h₁,F.d₁₀,F.d₁₀,map_smul]
  have hz : F.e (b,c) = 0 := by
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      exact sub_eq_zero.mpr (h₀ x)
    · apply LinearMap.ext
      intro x
      exact sub_eq_zero.mpr (h₁ x)
  let z : F.ZE K := ⟨(b,c),hz⟩
  refine ⟨z,LinearMap.ext fun x => ?_⟩
  obtain ⟨v,rfl⟩ := U.e.onto x
  rw [U.act_on]
  exact eq _

#print axioms full

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

