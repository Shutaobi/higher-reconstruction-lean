import HigherReconstruction.PeifferCechAction
import HigherReconstruction.D5GeoOddIW

/-! The base of the Čech calculation is the original local hypersurface.
The scalar map is obtained from the actual ordinary quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
open ResidueDual
universe u

namespace Ground
variable {K T A B : Type u} [Field K] [CommRing T] [Algebra K T] [Ring A] [Algebra K A]
    [Algebra T A] [IsScalarTower K T A] [Ring B] [Algebra K B]
    (q : A →ₐ[K] B) (onto : Function.Surjective q)

def scalar (T : Type u) [CommRing T] [Algebra T A] : Algebra T B :=
  (q.toRingHom.comp (algebraMap T A)).toAlgebra' (by
    intro c x
    obtain ⟨z,rfl⟩ := onto x
    change q (algebraMap T A c) * q z=q z*q (algebraMap T A c)
    rw [←map_mul,←map_mul,Algebra.commutes])

omit [Algebra K T] [IsScalarTower K T A] in
theorem scalar_apply (c : T) :
    letI := scalar q onto T
    algebraMap T B c=q (algebraMap T A c) := rfl

theorem tower :
    letI := scalar q onto T
    IsScalarTower K T B := by
  letI := scalar q onto T
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change algebraMap K B c=q (algebraMap T A (algebraMap K T c))
  rw [← IsScalarTower.algebraMap_apply,q.commutes]

omit [Algebra K T] [IsScalarTower K T A] in
theorem smul (c : T) (x : A) :
    letI := scalar q onto T
    q (c • x)=c • q x := by
  letI := scalar q onto T
  rw [Algebra.smul_def,Algebra.smul_def,map_mul]
  rfl

variable [Algebra (O K) B] [IsScalarTower K (O K) B] [Module.Finite (O K) B]
    [IsLocalRing T] (res : Function.Surjective (algebraMap K (T ⧸ IsLocalRing.maximalIdeal T)))

def chart : Chart K B := by
  letI := scalar q onto T
  letI := tower (T:=T) q onto
  exact Cech.actual (T:=T) res

theorem chart_base : (chart q onto res).T=T := rfl

end Ground

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
