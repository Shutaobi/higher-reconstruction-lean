import HigherReconstruction.DiagonalBRTVCWOmegaCupActualOrdinaryCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupStageRebase31
import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalFullGenerators31

/-! Every ordinary homogeneous product maps by Θ to the original
full SY cup. Both factors are supported at arity zero, so the
entire finite convolution is the single literal component product. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh (Homogeneous target compose compose_eval regrade regrade_eval)
open BoundedTheta (thetaHomogeneous thetaHomogeneous_positive)
open BoundedSingularStage (idx)
open BoundedSingularInternal (move)
open BoundedSingularHom (j)
open BoundedExterior (exteriorSign)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem thetaHomogeneous_cut_pos_zero31 (p q : ℤ) (n m : ℕ) (h : 0 < n+m)
    (f : Homogeneous A B p) (g : Homogeneous B C q) (i : ℤ) :
    boundedCupCut31 k p q 0 0 n m (thetaHomogeneous k p f) (thetaHomogeneous k q g) i = 0 := by
  cases n with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      rw [boundedCupCut31,thetaHomogeneous_positive,cupRow_zero_right31,LinearMap.comp_zero]
  | succ n =>
    rw [boundedCupCut31,thetaHomogeneous_positive,cupRow_zero_left31,LinearMap.comp_zero]

theorem thetaHomogeneous_zeroCup_apply31 (p q : ℤ)
    (f : Homogeneous A B p) (g : Homogeneous B C q) (i : ℤ) (x : stage k (A.term i) 0) :
    boundedCupCut31 k p q 0 0 0 0 (thetaHomogeneous k p f) (thetaHomogeneous k q g) i x =
      thetaHomogeneous k (p+q) (compose g f) 0 i x := by
  let j₀ := target i p
  let j₁ := target j₀ q
  let f₀ := atZero k (M:=A.term i) (N:=B.term j₀) (f i)
  let g₀ := atZero k (M:=B.term j₀) (N:=C.term j₁) (g j₀)
  have hr : cupRow31 k (M:=A.term i) (N:=B.term j₀) (P:=C.term j₁)
      (p:=0) (m:=0) (t:=0) (uₒ:=0) p q f₀ g₀ x = g j₀ (f i x) := by
    have hs : exteriorSign k (((0 : ℕ) : ℤ)*p+((0 : ℕ) : ℤ)*q) = 1 := by simp [exteriorSign]
    rw [cupRow31,hs,one_smul]
    rfl
  change move k C 0 (cupIdx31 p q 0 0 0 0 i) (cupRow31 k p q f₀ g₀ x) = compose g f i x
  rw [hr]
  exact (compose_eval g f i x).symm

theorem thetaHomogeneous_stage_comp31 (p q : ℤ) (f : Homogeneous A B p) (g : Homogeneous B C q) :
    boundedCupStage31 k p q 0 0 (thetaHomogeneous k p f) (thetaHomogeneous k q g) =
      thetaHomogeneous k (p+q) (compose g f) := by
  funext n i
  cases n with
  | zero =>
    change (∑ j : Fin 1, cupCutAtArity31 k p q 0 0 0 (thetaHomogeneous k p f)
      (thetaHomogeneous k q g) i j) = _
    rw [Fin.sum_univ_one]
    apply LinearMap.ext
    intro x
    exact thetaHomogeneous_zeroCup_apply31 k p q f g i x
  | succ n =>
    have hz (j : Fin ((n+1)+1)) :
        cupCutAtArity31 k p q 0 0 (n+1) (thetaHomogeneous k p f) (thetaHomogeneous k q g) i j = 0 := by
      let e : j.val+((n+1)-j.val)=n+1 := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
      have h : 0<j.val+((n+1)-j.val) := by rw [e]; omega
      change cupRowRebaseBoth31 k (p+q) i e (rfl : 0+0=0+0)
        (boundedCupCut31 k p q 0 0 j.val ((n+1)-j.val)
          (thetaHomogeneous k p f) (thetaHomogeneous k q g) i) = _
      rw [thetaHomogeneous_cut_pos_zero31 k p q j.val ((n+1)-j.val) h f g i,cupRowRebaseBoth_zero31]
    simp only [boundedCupStage31,hz,Finset.sum_const_zero,thetaHomogeneous_positive]

theorem thetaHomogeneous_j_comp31 (p q : ℤ) (f : Homogeneous A B p) (g : Homogeneous B C q) :
    boundedCupFull31 k p q (j k A B p 0 (thetaHomogeneous k p f)) (j k B C q 0 (thetaHomogeneous k q g)) =
      j k A C (p+q) 0 (thetaHomogeneous k (p+q) (compose g f)) := by
  rw [boundedCupFull_j_j31,thetaHomogeneous_stage_comp31]

theorem thetaHomogeneous_j_regrade31 {p q : ℤ} (e : p=q) (f : Homogeneous A B p) :
    j k A B q 0 (thetaHomogeneous k q (regrade e f)) =
      omegaFullDegree31 k A B e (j k A B p 0 (thetaHomogeneous k p f)) := by
  cases e
  have h : regrade (rfl : p=p) f = f := by
    funext i
    apply LinearMap.ext
    intro x
    rfl
  change j k A B p 0 (thetaHomogeneous k p (regrade (rfl : p=p) f)) = _
  exact congrArg (fun z => j k A B p 0 (thetaHomogeneous k p z)) h

#print axioms thetaHomogeneous_cut_pos_zero31
#print axioms thetaHomogeneous_stage_comp31
#print axioms thetaHomogeneous_j_comp31
#print axioms thetaHomogeneous_j_regrade31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
