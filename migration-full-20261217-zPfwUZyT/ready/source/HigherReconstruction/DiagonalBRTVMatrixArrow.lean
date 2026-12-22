import HigherReconstruction.DiagonalBRTVOrdPart
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

namespace Factor
variable (Q : Factor A f)

def arrow (a b : ℤ) (e : (a+1)%2 = b%2) :
    Q.size.part A a →ₗ[A] Q.size.part A b :=
  (Q.D.mulVecLin.domRestrict (Q.size.part A a)).codRestrict _ (by
    intro x i h
    change ∑ j, Q.D i j * x.val j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : 2*((a+Q.size.w j)/2) = a+Q.size.w j
    · rw [Q.odd i j (by omega),zero_mul]
    · rw [x.property j hj,mul_zero])

def d₁ := Q.arrow (-1) 0 rfl
def d₀ := Q.arrow 0 (-1) (by decide)

theorem even (x : Q.size.part A 0) : Q.d₁ (Q.d₀ x) = f • x := by
  classical
  apply Subtype.ext
  change Q.D.mulVec (Q.D.mulVec x.val) = f • x.val
  rw [Matrix.mulVec_mulVec,Q.square,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem odd_sq (x : Q.size.part A (-1)) : Q.d₀ (Q.d₁ x) = f • x := by
  classical
  apply Subtype.ext
  change Q.D.mulVec (Q.D.mulVec x.val) = f • x.val
  rw [Matrix.mulVec_mulVec,Q.square,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem free (i : ℤ) : Module.Free A (Q.size.part A i) :=
  Module.Free.of_basis ((Fold.basis Q.realize i).map (selectIso Q.realize i))

theorem finite (i : ℤ) : Module.Finite A (Q.size.part A i) :=
  Module.Finite.of_basis ((Fold.basis Q.realize i).map (selectIso Q.realize i))

def underlying : FiniteMF A f := by
  letI := Q.free 0
  letI := Q.free (-1)
  exact
    { E := Q.size.part A 0
      O := Q.size.part A (-1)
      finE := Q.finite 0
      finO := Q.finite (-1)
      d₁ := Q.d₁
      d₀ := Q.d₀
      even := LinearMap.ext Q.even
      odd := LinearMap.ext Q.odd_sq }

#print axioms arrow
#print axioms underlying
end Factor
end Z2
end HigherReconstruction.PointRecovery.Morita
end
