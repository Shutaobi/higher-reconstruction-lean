import HigherReconstruction.GVOdd

/-!
# Stable syzygy inverses give strict odd cycles inverse up to even boundaries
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

variable [Algebra K S]

omit [IsScalarTower S R N] in
theorem oneSide (a : M →ₗ[R] N) (b : N →ₗ[R] M)
    (ba : ViaFree (b.comp a - LinearMap.id))
    (x : F.ZU K) (y : F.turn.ZU K)
    (hx : ∀ v, V.e.p (x.val.1 v) = a (U.e.p v))
    (hy : ∀ w, U.e.p (y.val.1 w) = b (V.e.p w)) :
    ∃ c : MF.U S m n, F.d c =
      (F.zUU (F.turn.switchOdd y) x).val - (F.unity K).val := by
  let z := F.zUU (F.turn.switchOdd y) x - F.unity K
  have ha : U.act z = b.comp a - LinearMap.id := by
    apply LinearMap.ext
    intro u
    obtain ⟨v,rfl⟩ := U.e.onto u
    rw [U.act_on]
    change U.e.p (y.val.1 (x.val.1 v) - v) = b (a (U.e.p v)) - U.e.p v
    rw [map_sub,hy,hx]
  exact U.homotopy z (ha.symm ▸ ba)

include U V in
/-- A stable inverse over R suffices. Neither composition has to be the
identity on free summands; both homotopies are constructed explicitly. -/
theorem shifted (K : Type u) [Field K] [Algebra K S]
    (a : M →ₗ[R] N) (b : N →ₗ[R] M)
    (ba : ViaFree (b.comp a - LinearMap.id)) (ab : ViaFree (a.comp b - LinearMap.id)) :
    Nonempty (F.Shift K) := by
  obtain ⟨x,hx⟩ := U.liftOdd V K a
  obtain ⟨y,hy⟩ := V.liftOdd U K b
  refine ⟨⟨x,F.turn.switchOdd y,?_,U.oneSide V a b ba x y hx hy⟩⟩
  exact F.shifted_boundary _ _ (V.oneSide U b a ab y x hy hx)

#print axioms oneSide
#print axioms shifted

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

