import HigherReconstruction.GVTurn

/-!
# Every map to the opposite cokernel lifts to a closed odd pair
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}

variable {N : Type u} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]



namespace Frame
variable (U : Frame F M) (V : Frame F.turn N)

theorem liftOdd (K : Type u) [Field K] [Algebra K S] (a : M →ₗ[R] N) :
    ∃ z : F.ZU K, ∀ x : Fin n → S, V.e.p (z.val.1 x) = a (U.e.p x) := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property V.e.p
    ((a.restrictScalars S).comp U.e.p) V.e.onto
  have eq (x : Fin n → S) : V.e.p (b x) = a (U.e.p x) := LinearMap.congr_fun hb x
  obtain ⟨c,hc⟩ := V.e.factor (b.comp U.e.i) (fun v => by
    rw [LinearMap.comp_apply,eq,U.e.zero,map_zero])
  have fst : F.d₀ = V.e.i := V.first
  have h₁ (x : Fin m → S) : F.d₀ (c x) = b (F.d₁ x) := by
    rw [fst,U.first]
    exact hc x
  have h₀ (v : Fin n → S) : F.d₁ (b v) = c (F.d₀ v) := by
    apply F.d₀_inj h.reg
    rw [h₁,F.d₀₁,F.d₁₀,map_smul]
  have hz : F.d (b,-c) = 0 := by
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change F.d₁ (b x) + -(c (F.d₀ x)) = 0
      rw [h₀,add_neg_cancel]
    · apply LinearMap.ext
      intro x
      change F.d₀ (-(c x)) + b (F.d₁ x) = 0
      rw [map_neg,h₁,neg_add_cancel]
  exact ⟨⟨(b,-c),hz⟩,eq⟩

#print axioms liftOdd

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

