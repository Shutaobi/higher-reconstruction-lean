import HigherReconstruction.DiagonalWalkNativeHochTensorInsertion31

/-! The original signed ending scan computes the sum of literal
homogeneous tensor substitutions over every possible endpoint,
including the zero-length middle block. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d : S} {p q n : ℤ}
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 157000

def nativeHochTensorInsertionEval31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) : (L.hom x z).X n :=
  let j := u.deg+(q+1)
  let a : (L.hom y d).X j :=
    show (L.hom y d).X (u.deg+(q+1)) from
      (congrArg (·+(q+1)) (nativeHochShapeOf_deg31 u)) ▸
        G y d (nativeHochShapeOf31 u) (nativeHochPureTensor31 (nativeHochShapeOf31 u) (nativeHochValues31 u))
  let s := nativeHochShapeAppend31 (nativeHochShapeOf31 v) (.cons (z:=d) j (nativeHochShapeOf31 w))
  let b := nativeHochTupleAppend31 (nativeHochShapeOf31 v) (.cons (z:=d) j (nativeHochShapeOf31 w))
    (nativeHochValues31 v) (a,nativeHochValues31 w)
  (show nativeHochDeg31 s+(p+1)=n from by
    dsimp only [s,j]
    rw [nativeHochShapeAppend_deg31]
    change nativeHochDeg31 (nativeHochShapeOf31 v)+(u.deg+(q+1)-1+nativeHochDeg31 (nativeHochShapeOf31 w))+(p+1)=n
    rw [nativeHochShapeOf_deg31,nativeHochShapeOf_deg31]
    omega) ▸ F x z s (nativeHochPureTensor31 s b)

theorem nativeHochTensorInsertionEval_agrees31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) :
    nativeHochTensorInsertionEval31 F G v u w h =
      insertionTerm31 (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v u w h :=
  (nativeHochTensorInsertion31 F G v u w h).symm

def nativeHochTensorEndings31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y) :
    v.deg+u.deg+w.deg+(p+q+1)=n → (L.hom x z).X n :=
  Walk.rec (motive:=fun y w => ∀ u : Walk L y d,
      v.deg+u.deg+w.deg+(p+q+1)=n → (L.hom x z).X n)
    (fun u h => nativeHochTensorInsertionEval31 F G v u (.nil x) h)
    (fun {_ _ i} a t ih u h =>
      nativeHochTensorInsertionEval31 F G v u (.cons a t) h +
      ih (u.append (.cons a (.nil _))) (by
        rw [deg_append,deg_cons,deg_nil]
        change v.deg+u.deg+(i-1+t.deg)+(p+q+1)=n at h
        omega)) w u

theorem nativeHochTensorEndings_agrees31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (v : Walk L d z) (w : Walk L x y) :
    ∀ (u : Walk L y d) (h : v.deg+u.deg+w.deg+(p+q+1)=n),
    nativeHochTensorEndings31 F G v u w h =
      endings (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v u w h := by
  induction w with
  | nil =>
      intro u h
      exact nativeHochTensorInsertionEval_agrees31 F G v u (.nil x) h
  | @cons y t i a w ih =>
      intro u h
      let u' := u.append (.cons a (.nil y))
      have h' : v.deg+u'.deg+w.deg+(p+q+1)=n := by
        dsimp only [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      calc
        _ = nativeHochTensorInsertionEval31 F G v u (.cons a w) h+
            nativeHochTensorEndings31 F G v u' w h' := rfl
        _ = insertionTerm31 (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v u (.cons a w) h+
            endings (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v u' w h' :=
          congrArg₂ (·+·) (nativeHochTensorInsertionEval_agrees31 F G v u (.cons a w) h) (ih u' h')
        _ = _ := (endings_cons (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v u a w h).symm

#print axioms nativeHochTensorInsertionEval_agrees31
#print axioms nativeHochTensorEndings_agrees31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
