import HigherReconstruction.DiagonalWalkFiniteMatrixAlgebra31
import HigherReconstruction.DiagonalWalkCoeffs

/-! A literal finite sum over composable lifts of a matrix word. The
recursion runs over the original ordered list of arrows; the empty
word is the diagonal family. No Morita/comparison equivalence is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z : S} {i j l : Unit} {r p n : ℤ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000
local notation "B" => (Table.single (matrixAlgebra31 L))

def matrixWalk31 (a : Walk L x y) : Walk B () () :=
  Walk.rec (L:=L) (motive := fun _ _ => Walk B () ())
    (Walk.nil (L:=B) ())
    (fun {y z p} a _ ih => .cons (matrixSlot31 L y z p a) ih) a

theorem matrixWalk31_deg (a : Walk L x y) : (matrixWalk31 a).deg=a.deg := by
  induction a with
  | nil => rfl
  | cons b a ih => exact congrArg (_ + ·) ih

theorem matrixWalk31_append {d : S} (v : Walk L y z) (u : Walk L d y) :
    matrixWalk31 (v.append u) = (matrixWalk31 v).append (matrixWalk31 u) := by
  induction v with
  | nil => rfl
  | cons a v ih => exact congrArg (Walk.cons (matrixSlot31 L _ _ _ a)) ih

def matrixEval31 (f : TermsAt L r) (v : Walk L y z) (w : Walk B i j) :
    v.deg+w.deg+r=n → (L.hom x z).X n :=
  Walk.rec (L:=B) (motive := fun _ w => ∀ (y : S) (v : Walk L y z),
    v.deg+w.deg+r=n → (L.hom x z).X n)
    (fun y v h => if e : x=y then
      e.symm ▸ (show (L.hom y z).X n from f (n:=n) v (by rw [deg_nil,add_zero] at h; exact h))
      else 0)
    (fun {_ _ q} (a : MatrixDegree31 L q) w ih y v h => ∑ t : S,
      ih t (v.append (.cons (a t y) (.nil t))) (by
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega))
    w y v

theorem matrixEval31_nil (f : TermsAt L r) (v : Walk L y z) (h : v.deg+0+r=n) :
    matrixEval31 (x:=x) f v (.nil i) h =
      if e : x=y then e.symm ▸ (show (L.hom y z).X n from f (n:=n) v (by omega)) else 0 :=
  rfl

theorem matrixEval31_cons (f : TermsAt L r) (v : Walk L y z) (a : MatrixDegree31 L p)
    (w : Walk B i j) (h : v.deg+(p-1+w.deg)+r=n) :
    matrixEval31 (x:=x) f v (.cons (z:=l) a w) h =
      ∑ t : S, matrixEval31 (x:=x) (n:=n) f (v.append (.cons (a t y) (.nil t))) w
        (by rw [deg_append,deg_cons,deg_nil]; omega) :=
  rfl

def matrixExtendTerms31 (f : TermsAt L r) : TermsAt B r :=
  fun {_ _ n} w h x y => matrixEval31 (x:=x) (n:=n) f (.nil y) w
    (by rw [deg_nil,zero_add]; exact h)

theorem matrixExtendTerms31_nil (f : TermsAt L r) (h : (nil (L:=B) i).deg+r=n) :
    matrixExtendTerms31 f (.nil i) h =
      matrixDiag31 L (fun x => f (n:=n) (.nil x) h) := by
  funext x y
  by_cases e : x=y
  · subst y
    change matrixEval31 (x:=x) f (.nil x) (.nil i) _ = _
    rw [matrixEval31_nil,matrixDiag31_self,dif_pos rfl]
  · change matrixEval31 (x:=x) f (.nil y) (.nil i) _ = _
    rw [matrixEval31_nil,matrixDiag31_off L _ e,dif_neg e]

#print axioms matrixWalk31_deg
#print axioms matrixWalk31_append
#print axioms matrixEval31_nil
#print axioms matrixEval31_cons
#print axioms matrixExtendTerms31_nil
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
