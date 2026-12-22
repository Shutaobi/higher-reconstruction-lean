import HigherReconstruction.D5GeoMFEven
import HigherReconstruction.D5GeoMFPureMul

/-!
Given any ordinary stable-endomorphism description, identify its
marked image in the intrinsic folded ring. No odd information enters.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open Parity
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S}
set_option maxHeartbeats 800000

namespace MF

variable {F : MF S f m n} {R : Type u} [Ring R] [Algebra K R]
namespace Even
variable (P : F.Even K R)

theorem first_map :
    ∃ j : R →ₗ[K] F.Coh K, ∀ x : F.ZE K, j (P.classes.q x)=F.qE K x := by
  obtain ⟨t,ht⟩ := P.classes.q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.classes.onto)
  refine ⟨(F.qE K).comp t,fun x => ?_⟩
  apply sub_eq_zero.mp
  change F.qE K (t (P.classes.q x))-F.qE K x=0
  rw [← map_sub,F.qE_zero]
  apply (P.classes.zero _).mp
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun ht (P.classes.q x))

def first := Classical.choose P.first_map

theorem first_apply (x : F.ZE K) : P.first (P.classes.q x)=F.qE K x :=
  Classical.choose_spec P.first_map x

theorem first_one : P.first 1=1 := by rw [← P.one,first_apply,F.q_one]

theorem first_mul (x y : R) : P.first (x*y)=P.first x*P.first y := by
  obtain ⟨a,rfl⟩ := P.classes.onto x
  obtain ⟨b,rfl⟩ := P.classes.onto y
  rw [← P.mul,first_apply,first_apply,first_apply,F.q_ee]

def incl := AlgHom.ofLinearMap P.first P.first_one P.first_mul

theorem incl_apply (x : F.ZE K) : P.incl (P.classes.q x)=F.qE K x := P.first_apply x

theorem incl_inj : Function.Injective P.incl := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := P.classes.onto y
  rw [P.incl_apply,F.qE_zero] at hy
  exact (P.classes.zero x).mpr hy

end Even

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
