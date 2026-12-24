import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneSameDifferentialTensorFacesOldCompletedBasis
import HigherReconstruction.HRFormsOps

noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]

/-- A true linear form identification gives the exact coherent window
identification; its inverse has the same actual transitions. -/
def coherentChangeEquiv31 (G : Tower k) {U V : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (e : U ≃ₗ[k] V) : G.Limit U ≃ₗ[k] G.Limit V where
  toLinearMap := changeForm G.G G.down e.toLinearMap
  invFun := changeForm G.G G.down e.symm.toLinearMap
  left_inv x := by
    change changeForm G.G G.down e.symm.toLinearMap
      (changeForm G.G G.down e.toLinearMap x) = x
    rw [changeForm_comp]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun v => e.symm_apply_apply v)
    rw [h,changeForm_id]
  right_inv y := by
    change changeForm G.G G.down e.toLinearMap
      (changeForm G.G G.down e.symm.toLinearMap y) = y
    rw [changeForm_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun v => e.apply_symm_apply v)
    rw [h,changeForm_id]

omit [CharZero k] in
theorem coherentChangeAt31 (G : Tower k) {U V : Type}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (e : U ≃ₗ[k] V) (x : G.Limit U) (m : ℕ) :
    (coherentChangeEquiv31 G e x).val m = e.toLinearMap.lTensor (G.G m) (x.val m) := rfl

private theorem intervalTensorHighZero31 {V : Type} [AddCommGroup V] [Module k V]
    {e : ℤ} (h0 : e ≠ 0) (h1 : e ≠ 1) (v : V ⊗[k] ↥(piece k 1 e)) : v = 0 := by
  induction v with
  | zero => rfl
  | tmul a b =>
    rw [intervalHigherPieceZero31 k e h0 h1 b,TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha,hb,add_zero]

/-- In the actual completed grading at the one simplex, there are no hidden
higher form degrees. The carrier is exactly the old pair of polynomial windows.
The second coordinate is minus the dt coefficient: the old evolution convention
uses gamma'=d xi+[gamma,xi], whereas actual shifted curvature sums to zero. -/
abbrev IntervalPair31 (A : Ops k) :=
  (A.D 1).Limit (Polynomial k) × (A.D 0).Limit (Polynomial k)

def intervalPairRead31 (A : Ops k) (z : A.Zero 1) : IntervalPair31 A :=
  (coherentChangeEquiv31 (A.D 1) (intervalZeroEquiv31 k) (z 0),
   -(coherentChangeEquiv31 (A.D 0) (intervalOneEquiv31 k) (z 1)))

def intervalPairWrite31 (A : Ops k) (v : IntervalPair31 A) : A.Zero 1
  | 0 => (coherentChangeEquiv31 (A.D 1) (intervalZeroEquiv31 k)).symm v.1
  | 1 => (coherentChangeEquiv31 (A.D 0) (intervalOneEquiv31 k)).symm (-v.2)
  | _a+2 => 0

theorem intervalCompletedHighZero31 (A : Ops k) (z : A.Zero 1) (a : ℕ)
    (ha : 2 ≤ a) : z a = 0 := by
  apply Subtype.ext
  funext m
  change (z a).val m = 0
  exact intervalTensorHighZero31 (by omega : (a:ℤ) ≠ 0) (by omega : (a:ℤ) ≠ 1) _

private theorem intervalPairWrite_zero31 (A : Ops k) (v : IntervalPair31 A) :
    intervalPairWrite31 A v 0 =
      (coherentChangeEquiv31 (A.D 1) (intervalZeroEquiv31 k)).symm v.1 := rfl

private theorem intervalPairWrite_one31 (A : Ops k) (v : IntervalPair31 A) :
    intervalPairWrite31 A v 1 =
      (coherentChangeEquiv31 (A.D 0) (intervalOneEquiv31 k)).symm (-v.2) := rfl

private theorem intervalPairWrite_high31 (A : Ops k) (v : IntervalPair31 A) (a : ℕ) :
    intervalPairWrite31 A v (a+2) = 0 := rfl

private theorem intervalPairRead_fst31 (A : Ops k) (z : A.Zero 1) :
    (intervalPairRead31 A z).1 =
      coherentChangeEquiv31 (A.D 1) (intervalZeroEquiv31 k) (z 0) := rfl

private theorem intervalPairRead_snd31 (A : Ops k) (z : A.Zero 1) :
    (intervalPairRead31 A z).2 =
      -(coherentChangeEquiv31 (A.D 0) (intervalOneEquiv31 k) (z 1)) := rfl

private theorem intervalPairWriteRead31 (A : Ops k) (z : A.Zero 1) :
    intervalPairWrite31 A (intervalPairRead31 A z) = z := by
  funext a
  cases a with
  | zero =>
    rw [intervalPairWrite_zero31,intervalPairRead_fst31,LinearEquiv.symm_apply_apply]
  | succ a =>
    cases a with
    | zero =>
      rw [intervalPairWrite_one31,intervalPairRead_snd31,neg_neg,LinearEquiv.symm_apply_apply]
    | succ a =>
      rw [intervalPairWrite_high31,intervalCompletedHighZero31 A z (a+2) (by omega)]

private theorem intervalPairReadWrite31 (A : Ops k) (v : IntervalPair31 A) :
    intervalPairRead31 A (intervalPairWrite31 A v) = v := by
  apply Prod.ext
  · rw [intervalPairRead_fst31,intervalPairWrite_zero31,LinearEquiv.apply_symm_apply]
  · rw [intervalPairRead_snd31,intervalPairWrite_one31,LinearEquiv.apply_symm_apply,neg_neg]

def intervalPairEquiv31 (A : Ops k) : A.Zero 1 ≃ IntervalPair31 A where
  toFun := intervalPairRead31 A
  invFun := intervalPairWrite31 A
  left_inv := intervalPairWriteRead31 A
  right_inv := intervalPairReadWrite31 A

/-- The exact old polynomial rows are related by the fixed sign on the dt
component, at each true weight cut, with no new choice of a compatible series. -/
theorem intervalPairReadCut31 (A : Ops k) (z : A.Zero 1) (m : ℕ) :
    ((intervalPairRead31 A z).1.val m) =
      (intervalZeroEquiv31 k).toLinearMap.lTensor ((A.D 1).G m) ((z 0).val m) ∧
    ((intervalPairRead31 A z).2.val m) =
      -((intervalOneEquiv31 k).toLinearMap.lTensor ((A.D 0).G m) ((z 1).val m)) := ⟨rfl,rfl⟩

#print axioms coherentChangeAt31
#print axioms intervalCompletedHighZero31
#print axioms intervalPairEquiv31
#print axioms intervalPairReadCut31
end HigherReconstruction.HRForms
end
