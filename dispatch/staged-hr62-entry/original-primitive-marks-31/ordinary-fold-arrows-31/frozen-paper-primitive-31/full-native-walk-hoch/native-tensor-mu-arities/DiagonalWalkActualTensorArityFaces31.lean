import HigherReconstruction.DiagonalWalkActualTensorDFaces31
import HigherReconstruction.DiagonalWalkLow

/-! Literal native specialization of the general tensor differential:
no input face at arity zero, exactly one unary face at arity one, and
one binary contraction with two unary faces at arity two. The two
outer faces are retained in the order of the original signed walk. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z : S} {p q r n : ℤ}
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 148000

theorem nativeHochActualTensorD_nil31 (f : multilinearTerms31 L r) (x : S) (h : 0+r=n) :
    (show nativeHochDeg31 (NativeHochShape31.nil x)+(r+1)=n+1 from by change 0+(r+1)=n+1;omega) ▸
      ((nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)) x x
        (.nil x) (nativeHochPureTensor31 (.nil x) PUnit.unit) =
      (L.hom x x).d n (rawCoeff31 f.val (.nil x) h) := by
  refine (nativeHochActualTensorD_standard31 f (.nil x) PUnit.unit h).trans ?_
  rw [rhs_empty,sub_zero]

theorem nativeHochRhs_one_faces31 (f : TermsAt L r) (a : (L.hom x y).X p)
    (h : (cons a (.nil x)).deg+r+1=n) :
    rhs f (cons a (.nil x)) h =
      front f (cons a (.nil x)) h+
        (inside f (.nil y) a (.nil x) (by rw [deg_nil,zero_add];exact h)+
          finalFace f (.nil y) a (by rw [deg_nil,zero_add];exact h)) := by
  rw [rhs,scan_cons,following_nil,scan_nil,add_zero]

theorem nativeHochRhs_two_faces31 (f : TermsAt L r) (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (h : (cons a (.cons b (.nil x))).deg+r+1=n) :
    rhs f (cons a (.cons b (.nil x))) h =
      front f (cons a (.cons b (.nil x))) h+
        ((inside f (.nil z) a (.cons b (.nil x)) (by rw [deg_nil,zero_add];exact h)+
            collapse f (.nil z) a b (.nil x) (by rw [deg_nil,zero_add];exact h))+
          (inside f (.cons a (.nil y)) b (.nil x) (by
            simp only [deg_cons,deg_nil] at h ⊢;omega)+
           finalFace f (.cons a (.nil y)) b (by simp only [deg_cons,deg_nil] at h ⊢;omega))) := by
  simp only [rhs,scan_cons,following_cons,following_nil,scan_nil,add_zero]

#print axioms nativeHochActualTensorD_nil31
#print axioms nativeHochRhs_one_faces31
#print axioms nativeHochRhs_two_faces31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
