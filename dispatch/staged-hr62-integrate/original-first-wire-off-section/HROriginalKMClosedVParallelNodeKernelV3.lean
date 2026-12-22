import HROriginalKMClosedVParallelNodeSections
import HROriginalKMClosedVRadical

/-! The actual reduced ideal in r=2 and r=3 is the kernel of
its three branch reads, not a quotient defining an unrelated
reduced replacement. Its image is characterized by the two
coordinate-node coincidences in ClosedVParallelNodeSections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
open HigherReconstruction.HROriginalKMPrimeDivisorIntersection
universe u
variable (K : Type u) [Field K]

def closedVParallelNodeRead (j : Bool) : ClosedVPivotPoly K →+*
    Polynomial K × (Polynomial K × Polynomial K) :=
  (closedVAxisRead K (!j) 0).prod ((closedVAxisRead K j 0).prod (closedVAxisRead K j 1))

private theorem closedVAxisMark_zero (j : Bool) :
    closedVAxisMark K j 0 = MvPolynomial.X j := by
  rw [closedVAxisMark, map_zero, sub_zero]

private theorem closedVAxisMark_one (j : Bool) :
    closedVAxisMark K j 1 = MvPolynomial.X j - 1 := by rw [closedVAxisMark, map_one]

private theorem closedVAxisRead_X_sub_one_nonzero : (Polynomial.X : Polynomial K)-1 ≠ 0 := by
  intro h
  have h₀ := congrArg (closedVPointValue K 0) h
  change closedVPointValue K 0 ((Polynomial.X : Polynomial K)-1) = closedVPointValue K 0 0 at h₀
  rw [map_sub, closedVPointValue_X, map_one, map_zero, zero_sub] at h₀
  exact neg_ne_zero.mpr one_ne_zero h₀

theorem closedVParallelNodeRead_ker (j : Bool) :
    RingHom.ker (closedVParallelNodeRead K j) =
      Ideal.span {MvPolynomial.X (!j) * (MvPolynomial.X j * (MvPolynomial.X j - 1))} := by
  let a := (MvPolynomial.X j : ClosedVPivotPoly K)
  let b := a-1
  let d := (MvPolynomial.X (!j) : ClosedVPivotPoly K)
  let I := Ideal.span {a}
  let J := Ideal.span {b}
  let D := Ideal.span {d}
  have hI : RingHom.ker (closedVAxisRead K j 0) = I := by rw [closedVAxisRead_ker, closedVAxisIdeal, closedVAxisMark_zero]
  have hJ : RingHom.ker (closedVAxisRead K j 1) = J := by rw [closedVAxisRead_ker, closedVAxisIdeal, closedVAxisMark_one]
  have hD : RingHom.ker (closedVAxisRead K (!j) 0) = D := by rw [closedVAxisRead_ker, closedVAxisIdeal, closedVAxisMark_zero]
  have hpI : I.IsPrime := by
    rw [← hI, closedVAxisRead_ker]
    exact closedVAxisIdeal_prime K j 0
  have hpD : D.IsPrime := by
    rw [← hD, closedVAxisRead_ker]
    exact closedVAxisIdeal_prime K (!j) 0
  have hb : b ∉ I := by
    intro h
    rw [← hI] at h
    have hz := RingHom.mem_ker.mp h
    change closedVAxisRead K j 0 (MvPolynomial.X j - 1) = 0 at hz
    rw [map_sub, closedVAxisRead_selected, map_zero, map_one, zero_sub] at hz
    exact neg_ne_zero.mpr one_ne_zero hz
  have hab : a*b ∉ D := by
    intro h
    rw [← hD] at h
    have hz := RingHom.mem_ker.mp h
    have ha : closedVAxisRead K (!j) 0 (MvPolynomial.X j) = Polynomial.X := by
      have h := closedVAxisRead_other K (!j) 0
      rwa [Bool.not_not] at h
    change closedVAxisRead K (!j) 0 (MvPolynomial.X j * (MvPolynomial.X j - 1)) = 0 at hz
    rw [map_mul, map_sub, map_one, ha] at hz
    exact mul_ne_zero Polynomial.X_ne_zero (closedVAxisRead_X_sub_one_nonzero K) hz
  have h₀ : RingHom.ker (closedVParallelNodeRead K j) = D ⊓ (I ⊓ J) := by
    ext z
    rw [RingHom.mem_ker]
    change (closedVAxisRead K (!j) 0 z,(closedVAxisRead K j 0 z,closedVAxisRead K j 1 z)) = (0,(0,0)) ↔
      z ∈ D ⊓ (I ⊓ J)
    rw [← hD, ← hI, ← hJ]
    constructor
    · intro h
      exact ⟨RingHom.mem_ker.mpr (congrArg Prod.fst h),
        ⟨RingHom.mem_ker.mpr (congrArg (fun v => v.2.1) h),
          RingHom.mem_ker.mpr (congrArg (fun v => v.2.2) h)⟩⟩
    · intro h
      exact Prod.ext (RingHom.mem_ker.mp h.1)
        (Prod.ext (RingHom.mem_ker.mp h.2.1) (RingHom.mem_ker.mp h.2.2))
  exact h₀.trans (congrArg (fun Q => D ⊓ Q) (principalPrimeDivisor_inter hpI hb).symm
    |>.trans (principalPrimeDivisor_inter hpD hab).symm)

theorem closedVReducedModelTwo_ker :
    RingHom.ker (closedVParallelNodeRead K true) =
      Ideal.span {closedVReducedEquation 2 (closedVp K) (closedVq K)} := by
  rw [closedVParallelNodeRead_ker]
  change Ideal.span {closedVp K * (closedVq K * (closedVq K-1))} =
    Ideal.span {closedVp K * closedVq K * (1-closedVq K)}
  rw [show closedVp K * closedVq K * (1-closedVq K) =
      -(closedVp K * (closedVq K * (closedVq K-1))) by ring, Ideal.span_singleton_neg]

theorem closedVReducedModelThree_ker :
    RingHom.ker (closedVParallelNodeRead K false) =
      Ideal.span {closedVReducedEquation 3 (closedVp K) (closedVq K)} := by
  rw [closedVParallelNodeRead_ker]
  change Ideal.span {closedVq K * (closedVp K * (closedVp K-1))} =
    Ideal.span {closedVp K * closedVq K * (closedVp K-1)}
  rw [show closedVq K * (closedVp K * (closedVp K-1)) =
    closedVp K * closedVq K * (closedVp K-1) by ring]

#print axioms closedVParallelNodeRead_ker
#print axioms closedVReducedModelTwo_ker
#print axioms closedVReducedModelThree_ker
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
