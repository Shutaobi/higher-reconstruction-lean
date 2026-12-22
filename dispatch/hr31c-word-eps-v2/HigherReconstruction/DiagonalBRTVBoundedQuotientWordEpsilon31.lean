import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31
import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalNCompat
import HigherReconstruction.DiagonalBRTVBoundedQuotientMergeNCompat
import HigherReconstruction.DiagonalBRTVBoundedHomUnit
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}
def epsilonBlock31 (X : BoundedCoh R) (hX : K X) : (block k K X 1 X (-1) : Type (u+1)) :=
  onePure k K (A:=X) (B:=X) (-1) (⟨X,hX⟩,0) (idHom X) (idHom X)
def epsilonWord31 (X : BoundedCoh R) (hX : K X) : Word k K X X (-1) :=
  wordIn k K 1 (-1) (epsilonBlock31 k K X hX)
private theorem epsPureZeroLeft31 (q : ℤ) (i : OneIdx K) (f : Homogeneous A i.1.val i.2) :
    onePure k K (B:=B) q i 0 f = 0 := by
  simp only [onePure, show (ULift.up (0 : Homogeneous i.1.val B (q+1-i.2)) :
    (block k K i.1.val 0 B (q+1-i.2) : Type (u+1))) = 0 from rfl,
    TensorProduct.zero_tmul, map_zero]
private theorem epsPureZeroRight31 (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2)) :
    onePure k K (A:=A) q i g 0 = 0 := by
  simp only [onePure, show (ULift.up (0 : Homogeneous A i.1.val i.2) :
    (block k K A 0 i.1.val i.2 : Type (u+1))) = 0 from rfl,
    TensorProduct.tmul_zero, map_zero]
theorem epsilonBlock31_merge (X : BoundedCoh R) (hX : K X) :
    mergeOne k K (-1) (epsilonBlock31 k K X hX) = (ULift.up (idHom X) : (block k K X 0 X 0 : Type (u+1))) := by
  have hc : compose (idHom X) (idHom X) = idHom X :=
    (comp_id_left (idHom X)).trans (regrade_refl_word (idHom X))
  have hs : degreeSign k 0 = 1 := by simp [degreeSign]
  calc
    _ = ULift.up (algebraMap k R (degreeSign k 0) •
        regrade (rfl : (0:ℤ)=0) (compose (idHom X) (idHom X))) :=
      mergeOne_pure k K (A:=X) (B:=X) (-1) ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ)) (idHom X) (idHom X)
    _ = _ := by simp only [hs, map_one, one_smul, regrade_refl_word, hc]
theorem epsilonBlock31_internal (X : BoundedCoh R) (hX : K X) :
    internalOne k K (-1) (epsilonBlock31 k K X hX) = 0 := by
  calc
    _ = onePure k K 0 ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ)) (regrade (rfl : (1:ℤ)=1) (delta 0 (idHom X))) (idHom X) +
        degreeSign k (-1) • onePure k K 0 ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (1:ℤ)) (regrade (rfl : (0:ℤ)=0) (idHom X)) (delta 0 (idHom X)) :=
      internalOne_pure k K (A:=X) (B:=X) (-1) ((⟨X,hX⟩ : {Y : BoundedCoh R // K Y}), (0:ℤ)) (idHom X) (idHom X)
    _ = _ := by simp only [idHom_closed, regrade_refl_word, epsPureZeroLeft31,
      epsPureZeroRight31, smul_zero, add_zero]
theorem wordD31_epsilon (X : BoundedCoh R) (hX : K X) :
    wordD31 k K (-1) (epsilonWord31 k K X hX) = zeroWord k K (idHom X) := by
  let E := epsilonBlock31 k K X hX
  have hi : internalN k K X 1 X (-1) E = 0 :=
    (LinearMap.congr_fun (internalN_one k K (A:=X) (B:=X) (-1)) E).trans
      (epsilonBlock31_internal k K X hX)
  have hm : mergeN k K X 0 X (-1) E =
      (ULift.up (idHom X) : (block k K X 0 X 0 : Type (u+1))) :=
    (LinearMap.congr_fun (mergeN_zero k K (A:=X) (B:=X) (-1)) E).trans
      (epsilonBlock31_merge k K X hX)
  calc
    _ = wordIn k K 1 0 (internalN k K X 1 X (-1) E) +
        wordIn k K 0 0 (mergeN k K X 0 X (-1) E) :=
      wordD31_wordIn_succ k K (-1) 0 E
    _ = wordIn k K (A:=X) (B:=X) 1 0 0 + zeroWord k K (idHom X) :=
      congrArg₂ (· + ·) (congrArg (wordIn k K 1 0) hi) (congrArg (wordIn k K 0 0) hm)
    _ = _ := by simp only [map_zero, zero_add]
#print axioms epsilonBlock31_merge
#print axioms epsilonBlock31_internal
#print axioms wordD31_epsilon
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
