import HigherReconstruction.D5GeoExtTwoFree

/-!
At degree two write d₂ = i₂ p₂, d₃ = i₃ p₃. The cycle
condition x d₃ = 0 is precisely descent through p₂.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R X Y Z P Q : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (r : Slice R Z Q Y)
set_option maxHeartbeats 300000

namespace Degree
open Fibre.Through
variable {T V W : Type u} [AddCommGroup T] [Module R T]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (s : Slice R T V Z) (j : W →ₗ[R] T) (hj : Function.Surjective j)


def Cycles := LinearMap.ker (restrict R (s.i.comp j))

theorem cycle_iff (a : V →ₗ[R] R) :
    a ∈ Cycles s j ↔ ∀ y, a (s.i (j y))=0 := by
  constructor
  · exact fun h y => LinearMap.congr_fun h y
  · exact fun h => LinearMap.ext h

def cycle : (Z →ₗ[R] R) →ₗ[R] Cycles s j :=
  (restrict R s.p).codRestrict _ (fun a => (cycle_iff s j _).mpr (fun y => by
    change a (s.p (s.i (j y)))=0
    rw [s.zero,map_zero]))

theorem cycle_apply (a : Z →ₗ[R] R) (v : V) :
    (cycle s j a).val v=a (s.p v) := rfl

theorem cycle_inj : Function.Injective (cycle s j) := by
  intro a b hab
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := s.onto y
  exact LinearMap.congr_fun (congrArg Subtype.val hab) v

include hj in
theorem cycle_onto : Function.Surjective (cycle s j) := by
  intro z
  obtain ⟨a,ha⟩ := s.descend z.val (fun y => by
    obtain ⟨v,rfl⟩ := hj y
    exact (cycle_iff s j z.val).mp z.property v)
  exact ⟨a,Subtype.ext (LinearMap.ext ha)⟩

def cobound : (Q →ₗ[R] R) →ₗ[R] Cycles s j :=
  (cycle s j).comp (restrict R r.i)

theorem cobound_apply (a : Q →ₗ[R] R) (v : V) :
    (cobound r s j a).val v=a (r.i (s.p v)) := rfl

def equiv : (Z →ₗ[R] R) ≃ₗ[R] Cycles s j :=
  LinearEquiv.ofBijective (cycle s j) ⟨cycle_inj s j,cycle_onto s j hj⟩

def classes : Cycles s j →ₗ[R] Cokernel r :=
  (cl r).comp (equiv s j hj).symm.toLinearMap

theorem classes_apply (a : Z →ₗ[R] R) :
    classes r s j hj (cycle s j a) = cl r a :=
  congrArg (cl r) ((equiv s j hj).symm_apply_apply a)

theorem classes_onto : Function.Surjective (classes r s j hj) := by
  intro z
  obtain ⟨a,rfl⟩ := cl_onto r z
  exact ⟨_,classes_apply r s j hj a⟩

theorem classes_zero (x : Cycles s j) :
    classes r s j hj x=0 ↔ ∃ b : Q →ₗ[R] R, b.comp (r.i.comp s.p)=x.val := by
  obtain ⟨a,rfl⟩ := cycle_onto s j hj x
  rw [classes_apply,cl_zero]
  apply exists_congr
  intro b
  constructor
  · intro hb
    rw [←LinearMap.comp_assoc,hb]
    rfl
  · intro hb
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := s.onto z
    exact LinearMap.congr_fun hb v

theorem boundary_iff (x : Cycles s j) :
    classes r s j hj x=0 ↔ x ∈ LinearMap.range (cobound r s j) := by
  rw [classes_zero, LinearMap.mem_range]
  apply exists_congr
  intro b
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def quoEquiv (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (onto : Function.Surjective f) : (A ⧸ LinearMap.ker f) ≃ₗ[R] B :=
  f.quotKerEquivOfSurjective onto

def degreeTwo := quoEquiv (R:=R) ↥(Cycles s j) (Cokernel r) (classes r s j hj)
  (classes_onto r s j hj)

end Degree
end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
