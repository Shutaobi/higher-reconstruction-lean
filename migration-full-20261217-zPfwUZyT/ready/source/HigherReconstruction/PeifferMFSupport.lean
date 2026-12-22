import HigherReconstruction.PeifferMFDerivative

/-! # The full Jacobian ideal lands in the kernel of the actual structure map -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open SeriesRing ResidueDual.Series
universe u
variable {S T M : Type u} [CommRing S] [CommRing T] [Algebra S T]
  [AddCommGroup M] [Module S M] [Module T M] [IsScalarTower S T M]
  {m n : ℕ}
variable (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]
variable (C : Corner T M) (h : Hyp S T)

include h in
theorem jacobian_slice (e : Slice S (Fin m → S) (Fin n → S) M) (D : Diff S) :
    algebraMap S T (D.toAddMonoidHom h.w) ∈ supportIdeal T (C.A k) := by
  obtain ⟨d,hd⟩ := h.pair e
  exact C.factor_killed k (d.factors D hd)

variable [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] [IsLocalRing T]
  [Module.Finite T M] {d : ℕ}
  (p : Depth.Parameters S (d+1)) (mcm : Depth.AtLeast T M d)

include p mcm in
theorem jacobian_mcm (D : Diff S) :
    algebraMap S T (D.toAddMonoidHom h.w) ∈ supportIdeal T (C.A k) := by
  obtain ⟨_,_,⟨e⟩⟩ := mcm_presentation h p mcm
  exact jacobian_slice k C h e D

include p mcm in
theorem jacobian_ideal :
    Ideal.span (Set.range fun D : Diff S => D.toAddMonoidHom h.w) ≤
      Ideal.comap (algebraMap S T) (supportIdeal T (C.A k)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨D,rfl⟩
  exact jacobian_mcm k C h p mcm D

#print axioms jacobian_slice
#print axioms jacobian_mcm
#print axioms jacobian_ideal
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

