import HigherReconstruction.HEPair

/-!
# The honest image of the lifting map, before considering obstructions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



open Cech.Time
variable {t : R} {q : N →ₗ[R] B}

theorem divided (qt : Principal t q) (rn : Cech.Time.Regular t N)
    (a : M →ₗ[R] N) (z : ∀ m, q (a m)=0) :
    ∃ b : M →ₗ[R] N, t • b = a := by
  choose b hb using fun m => (qt.ker _).mp (z m)
  let f : M →ₗ[R] N := {
    toFun := b
    map_add' := by
      intro x y
      apply rn
      dsimp only
      rw [smul_add,hb,hb,hb,map_add]
    map_smul' := by
      intro r x
      apply rn
      change t • b (r • x) = t • r • b x
      rw [smul_comm t r,hb,hb,map_smul] }
  exact ⟨f,LinearMap.ext hb⟩

/-- The reduction of Hom embeds into Hom to the reduction. This
statement uses nonzerodivisibility on the target, not on End(M). -/
def compare (M : Type u) [AddCommGroup M] [Module R M] (qt : Principal t q) :
    Mod t (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] B) :=
  (multiples t (M →ₗ[R] N)).liftQ (LinearMap.compRight R q) (by
    intro f hf
    obtain ⟨g,hg⟩ := hf
    change t • g = f at hg
    apply LinearMap.ext
    intro x
    change q (f x) = 0
    rw [←hg]
    exact (qt.ker _).mpr ⟨g x,rfl⟩)

theorem compare_at (qt : Principal t q) (a : M →ₗ[R] N) (x : M) :
    compare M qt (reduce t _ a) x = q (a x) := rfl

theorem inject (qt : Principal t q) (rn : Cech.Time.Regular t N) :
    Function.Injective (compare M qt) := by
  intro v w e
  obtain ⟨a,ha⟩ := onto t _ (v-w)
  have z : compare M qt (reduce t _ a) = 0 := by rw [ha,map_sub,e,sub_self]
  apply sub_eq_zero.mp
  rw [←ha,Cech.Time.zero]
  exact divided qt rn a (fun x => LinearMap.congr_fun z x)

#print axioms divided
#print axioms compare_at
#print axioms inject

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

