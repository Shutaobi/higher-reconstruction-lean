import D5ActualAffineCBHRepDeltaTestPoint
import Mathlib.Algebra.Algebra.Tower

/-! The literal fixed-projector test functor under scalar restriction.
At an ordinary map killing all six moments the test is exactly the
same zero-moment test, over every commutative test algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta

universe u v w
variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
variable (lam : Option V → R)

def testPointAcrossScalarTower :
    TestPoint lam A ≃ TestPoint (fun j => algebraMap R S (lam j)) A where
  toFun x :=
    ⟨x.arrow, x.block, fun j => by
      change momentForm x.arrow j = algebraMap S A (algebraMap R S (lam j)) • DeltaMatrices.E A j
      rw [← IsScalarTower.algebraMap_apply R S A]
      exact x.moment j⟩
  invFun y :=
    ⟨y.arrow, y.block, fun j => by
      rw [IsScalarTower.algebraMap_apply R S A]
      exact y.moment j⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

theorem testPointAcrossScalarTower_arrow (x : TestPoint lam A) (a : Arrow) :
    (testPointAcrossScalarTower S lam x).arrow a = x.arrow a :=
  rfl

def testPointOrdinaryCentral (h0 : ∀ j, algebraMap R S (lam j) = 0) :
    TestPoint lam A ≃ TestPoint (fun _ : Option V => (0 : S)) A where
  toFun x :=
    ⟨x.arrow, x.block, fun j => by
      have hr : algebraMap R A (lam j) = 0 := by
        rw [IsScalarTower.algebraMap_apply R S A, h0 j, map_zero]
      simpa only [hr, map_zero] using x.moment j⟩
  invFun y :=
    ⟨y.arrow, y.block, fun j => by
      rw [IsScalarTower.algebraMap_apply R S A, h0 j]
      exact y.moment j⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

theorem testPointOrdinaryCentral_arrow (h0 : ∀ j, algebraMap R S (lam j) = 0)
    (x : TestPoint lam A) (a : Arrow) :
    (testPointOrdinaryCentral S lam h0 x).arrow a = x.arrow a :=
  rfl

#print axioms testPointAcrossScalarTower
#print axioms testPointAcrossScalarTower_arrow
#print axioms testPointOrdinaryCentral
#print axioms testPointOrdinaryCentral_arrow
end UniversalDelta
