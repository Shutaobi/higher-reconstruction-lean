import HigherReconstruction.GSFrame

/-!
# The even cochain action respects products, units, scalars, and time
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

theorem act_mul (x y : F.ZE K) : U.act (F.zEE x y) = U.act x * U.act y := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [Module.End.mul_apply,U.act_on,U.act_on,U.act_on]
  rfl

theorem act_one (K : Type u) [Field K] [Algebra K S] : U.act (F.unity K) = 1 := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [U.act_on]
  rfl

theorem act_time {T : Type u} [CommRing T] [Algebra K T] (D : Disk K S T) :
    U.act ((F.times D).flip.cycles (F.unity K)) =
      algebraMap R (Module.End R M) (algebraMap S R D.t) := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [U.act_on]
  change U.e.p (D.t • w) = algebraMap S R D.t • U.e.p w
  rw [map_smul,IsScalarTower.algebraMap_smul]

variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

def action (K : Type u) [Field K] [Algebra K S] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsScalarTower K S M] : F.ZE K →ₗ[K] Module.End R M where
  toFun := U.act
  map_add' x y := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := U.e.onto v
    rw [LinearMap.add_apply,U.act_on,U.act_on,U.act_on]
    exact map_add U.e.p _ _
  map_smul' a x := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := U.e.onto v
    rw [LinearMap.smul_apply,U.act_on,U.act_on]
    exact map_smul (U.e.p.restrictScalars K) a _

#print axioms act_mul
#print axioms act_time
#print axioms action

end Frame

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

