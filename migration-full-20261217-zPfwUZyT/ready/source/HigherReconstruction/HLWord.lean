import HigherReconstruction.HLTurn

/-!
# Compute an odd-even-odd word on the original cokernel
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
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]

theorem odd_word (a : M →ₗ[R] N) (b : N →ₗ[R] M)
    (x : F.ZU K) (y : F.turn.ZU K)
    (hx : ∀ v, V.e.p (x.val.1 v) = a (U.e.p v))
    (hy : ∀ w, U.e.p (y.val.1 w) = b (V.e.p w))
    (z z' : F.ZE K) :
    U.act (F.zUU (F.turn.switchOdd y) (F.zEU z x) - z') =
      b.comp ((V.act (F.switchEven z)).comp a) - U.act z' := by
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := U.e.onto w
  rw [U.act_on,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,U.act_on]
  change U.e.p (y.val.1 (z.val.2 (x.val.1 v)) - z'.val.1 v) =
    b (V.act (F.switchEven z) (a (U.e.p v))) - U.e.p (z'.val.1 v)
  rw [map_sub,hy,←hx,V.act_on]
  rfl

theorem word_bound (c : StablePair R M N)
    (x : F.ZU K) (y : F.turn.ZU K)
    (hx : ∀ v, V.e.p (x.val.1 v) = c.a (U.e.p v))
    (hy : ∀ w, U.e.p (y.val.1 w) = c.b (V.e.p w))
    (z z' : F.ZE K)
    (d : ViaFree (c.b.comp ((V.act (F.switchEven z)).comp c.a) - U.act z')) :
    ∃ r : MF.U S m n, F.d r =
      (F.zUU (F.turn.switchOdd y) (F.zEU z x)).val - z'.val := by
  apply U.homotopy (F.zUU (F.turn.switchOdd y) (F.zEU z x) - z')
  rw [U.odd_word V _ _ x y hx hy]
  exact d

#print axioms odd_word
#print axioms word_bound
end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

