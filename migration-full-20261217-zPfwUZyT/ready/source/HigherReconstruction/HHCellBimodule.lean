import HigherReconstruction.HHCellRight
import HigherReconstruction.HHPrimitiveEnveloping

/-!
# The enveloping algebra acts on the cohomology of Λ

The two actions are induced by the literal multiplication. Independence
of arbitrary degree-zero lifts is a consequence of the two primitive
computations. Their commutation produces an algebra map out of R⊗Rᵒᵖ.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap BarCoderivation BarDesuspension BarMarked MulOpposite
noncomputable section
universe u
variable {k A R Λ : Type u} [Field k] [Ring R] [Algebra k R] [Ring Λ] [Algebra k Λ]
  {N : Model k A R} (P : DGSide N Λ)

open HHPrimitive
open scoped TensorProduct
namespace Presents
variable {P} (q : Presents P) (i : ℤ)

def rightAlg : Rᵐᵒᵖ →ₐ[k] Module.End k (Cohom P i) where
  toFun r := rightCohom P i (q.rep r.unop)
  map_one' := by
    apply LinearMap.ext
    intro x
    exact (q.right_congr i (a:=q.rep 1) (b:=⟨1,P.one_weight⟩)
      ((q.π_rep _).trans (map_one P.π).symm) x).trans (right_one P i x)
  map_mul' r s := by
    apply LinearMap.ext
    intro x
    let a : P.weight 0 := ⟨(q.rep s.unop).val*(q.rep r.unop).val,
      mul_zero_weight P (q.rep s.unop).property (q.rep r.unop).property⟩
    have h : P.π (q.rep (r*s).unop).val = P.π a.val := by
      change _ = P.π ((q.rep s.unop).val*(q.rep r.unop).val)
      rw [q.π_rep,unop_mul,map_mul,q.π_rep,q.π_rep]
    exact (q.right_congr i h x).trans (right_mul P i (q.rep s.unop) (q.rep r.unop) x)
  map_zero' := by
    apply LinearMap.ext
    intro x
    exact (q.right_congr i (a:=q.rep 0) (b:=0)
      ((q.π_rep _).trans (map_zero P.π).symm) x).trans (right_zero P i x)
  map_add' r s := by
    apply LinearMap.ext
    intro x
    have h : P.π (q.rep (r+s).unop).val = P.π (q.rep r.unop + q.rep s.unop).val := by
      rw [q.π_rep,unop_add,Submodule.coe_add,map_add,q.π_rep,q.π_rep]
    exact (q.right_congr i h x).trans (right_add P i (q.rep r.unop) (q.rep s.unop) x)
  commutes' c := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := cls_surjective P i x
    let u : P.weight 0 := ⟨c • (1:Λ), (P.weight 0).smul_mem _ P.one_weight⟩
    have h : P.π (q.rep (algebraMap k R c)).val = P.π u.val := by
      change _ = P.π (c • (1:Λ))
      rw [q.π_rep,map_smul,map_one,Algebra.smul_def,mul_one]
    change rightCohom P i (q.rep (algebraMap k R c)) (cls P i z) = c • cls P i z
    rw [q.right_congr i h,right_apply,← map_smul]
    apply congrArg (cls P i)
    apply Subtype.ext
    change z.val * (c • (1:Λ)) = _
    rw [mul_smul_comm,mul_one]
    rfl

def leftAlg : R →ₐ[k] Module.End k (q.Graded i) :=
  Algebra.lsmul k k (q.Graded i) (A:=R)

theorem left_right (r : R) (s : Rᵐᵒᵖ) :
    Commute (q.leftAlg i r) (q.rightAlg i s) :=
  LinearMap.ext fun x => HHSemi.commute P i (q.rep r) (q.rep s.unop) x

def envAlg : Env k R →ₐ[k] Module.End k (q.Graded i) :=
  Algebra.TensorProduct.lift (q.leftAlg i) (q.rightAlg i) (q.left_right i)

theorem env_pure (r : R) (s : Rᵐᵒᵖ) (x : Cohom P i) :
    q.envAlg i (r ⊗ₜ[k] s) x =
      leftCohom P i (q.rep r) (rightCohom P i (q.rep s.unop) x) := rfl

theorem env_left (r : R) (x : Cohom P i) :
    q.envAlg i (leftIncl k R r) x = leftCohom P i (q.rep r) x := by
  change (q.leftAlg i r) ((q.rightAlg i 1) x) = _
  rw [map_one]
  rfl

theorem env_right (r : R) (x : Cohom P i) :
    q.envAlg i (rightIncl k R (op r)) x = rightCohom P i (q.rep r) x := by
  change (q.leftAlg i 1) ((q.rightAlg i (op r)) x) = _
  rw [map_one]
  rfl

theorem env_left_class (a : P.weight 0) (z : cycles P i) :
    q.envAlg i (leftIncl k R (P.π a.val)) (cls P i z) = cls P i (leftCycle P i a z) := by
  rw [env_left,q.congr i (a:=q.rep _) (b:=a) (q.π_rep _),left_apply]

theorem env_right_class (a : P.weight 0) (z : cycles P i) :
    q.envAlg i (rightIncl k R (op (P.π a.val))) (cls P i z) = cls P i (rightCycle P i a z) := by
  rw [env_right,q.right_congr i (a:=q.rep _) (b:=a) (q.π_rep _),right_apply]

end Presents
end
end HigherReconstruction.HHSemi
