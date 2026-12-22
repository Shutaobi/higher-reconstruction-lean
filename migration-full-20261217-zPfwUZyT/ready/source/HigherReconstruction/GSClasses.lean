import HigherReconstruction.GSLift
import HigherReconstruction.GSAction
import HigherReconstruction.GSBoundary
import HigherReconstruction.GSNull

/-!
# Even classes are exactly stable endomorphisms, including the marked time action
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

/-- Cohomology of the literal endomorphism complex, with finite-free
factorizations computed in R rather than in the ambient S. -/
def classes (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M] :
    Parity.Classes (F.chain K).flip (Stable R M) where
  q := (Ideal.Quotient.mkₐ K (freeIdeal R M)).toLinearMap.comp (U.action K)
  onto := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,hz⟩ := U.full K a
    exact ⟨z,congrArg (Ideal.Quotient.mk (freeIdeal R M)) hz⟩
  zero z := by
    change Ideal.Quotient.mk (freeIdeal R M) (U.act z) = 0 ↔
      ∃ y : MF.U S m n, F.d y = z.val
    rw [stable_zero]
    exact ⟨U.homotopy z,fun ⟨y,hy⟩ => U.boundary z y hy⟩

variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

theorem classes_q (x : F.ZE K) :
    (U.classes K).q x = Ideal.Quotient.mk (freeIdeal R M) (U.act x) := rfl

theorem classes_mul (x y : F.ZE K) :
    (U.classes K).q (F.zEE x y) = (U.classes K).q x * (U.classes K).q y := by
  rw [classes_q,U.act_mul,map_mul,classes_q,classes_q]

theorem classes_one : (U.classes K).q (F.unity K) = 1 := by
  rw [classes_q,U.act_one,map_one]

theorem classes_time {T : Type u} [CommRing T] [Algebra K T] (D : Disk K S T) :
    (U.classes K).q ((F.times D).flip.cycles (F.unity K)) =
      Ideal.Quotient.mk (freeIdeal R M)
        (algebraMap R (Module.End R M) (algebraMap S R D.t)) := by
  rw [classes_q,U.act_time]

theorem classes_times {T : Type u} [CommRing T] [Algebra K T] (D : Disk K S T)
    (x : F.ZE K) :
    (U.classes K).q ((F.times D).flip.cycles x) =
      Ideal.Quotient.mk (freeIdeal R M)
        (algebraMap R (Module.End R M) (algebraMap S R D.t)) * (U.classes K).q x := by
  rw [←U.classes_time D,←U.classes_mul]
  rfl

#print axioms classes
#print axioms classes_mul
#print axioms classes_one
#print axioms classes_time
#print axioms classes_times

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

