import HigherReconstruction.GSFrame

/-!
# An explicit odd homotopy acts through the free R-module at the other vertex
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

theorem boundary (z : F.ZE K) (y : MF.U S m n) (hy : F.d y = z.val) :
    ViaFree (U.act z) := by
  obtain ⟨g,hg⟩ := h.down (U.e.p.comp y.2)
  refine ⟨Fin m → R,inferInstance,inferInstance,inferInstance,inferInstance,U.dual.j,g,?_⟩
  intro v
  obtain ⟨x,rfl⟩ := U.e.onto v
  rw [U.dual.jp,hg,U.act_on,←hy]
  change U.e.p (y.2 (F.d₀ x)) = U.e.p (F.d₁ (y.1 x)+y.2 (F.d₀ x))
  rw [map_add,U.first,U.e.zero,zero_add]

#print axioms boundary

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

