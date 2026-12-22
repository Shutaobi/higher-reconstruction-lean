import HigherReconstruction.GTSurface
import HigherReconstruction.GRQuot

/-!
# Specialization intertwines the induced maps on the actual cokernels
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


variable {T : Type u} [CommRing T] [Algebra K S] [Algebra K T] {g : T}
attribute [local instance] MF.scalars

namespace MF
/-- Transport along equality of potentials, keeping the underlying
maps and modules definitionally unchanged. -/
def retag (B : MF S f m n) {f' : S} (e : f=f') : MF S f' m n where
  d₀ := B.d₀
  d₁ := B.d₁
  d₀₁ x := by rw [←e,B.d₀₁]
  d₁₀ x := by rw [←e,B.d₁₀]
end MF

namespace Frame
variable (U : Frame F M) (D : Disk K S T)
    (q : Disk.Cut D F U.e) (eg : D.φ h.w = g) (reg : Function.Injective (g * ·))

/-- No arbitrary automorphism of the even algebra is inserted:
this square is literally the one on cokernels. -/
theorem act_cut (z : F.ZE K) (x : M) :
    q.π (U.act z x) =
      (((D.reduce F).retag eg).frame reg).act ((F.cut D).flip.cycles z) (q.π x) := by
  obtain ⟨v,rfl⟩ := U.e.onto x
  rw [U.act_on,q.square,q.square]
  let V := ((D.reduce F).retag eg).frame reg
  change _ = V.act ((F.cut D).flip.cycles z) (V.e.p (D.onFree n v))
  rw [V.act_on]
  change (D.reduce F).proj (D.onFree n (z.val.1 v)) =
    (D.reduce F).proj (D.onHom n n z.val.1 (D.onFree n v))
  rw [D.onHom_apply]

#print axioms act_cut
end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

