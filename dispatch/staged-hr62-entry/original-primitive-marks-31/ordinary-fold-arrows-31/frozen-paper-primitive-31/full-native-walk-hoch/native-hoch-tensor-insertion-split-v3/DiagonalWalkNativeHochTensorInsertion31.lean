import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalWalkActualInsertionTerm31

/-! A single actual insertion reads the middle tensor, regrades its
actual degree, and substitutes it into the outer tensor. The old
signed beginnings/endings sum uses precisely this insertion term. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y z d : S} {p q r n : ℤ}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 154000

theorem nativeHochTensorSlot31 (F : NativeHochTensorCochains31 L r)
    (v : Walk L y z) (u : Walk L x d) (a : (L.hom d y).X p)
    (h : v.deg+(p-1+u.deg)+r=n) :
    let t := nativeHochShapeAppend31 (nativeHochShapeOf31 v) (.cons (z:=y) p (nativeHochShapeOf31 u))
    let b := nativeHochTupleAppend31 (nativeHochShapeOf31 v) (.cons (z:=y) p (nativeHochShapeOf31 u))
      (nativeHochValues31 v) (a,nativeHochValues31 u)
    Slot (nativeHochTerms_ofTensor31 F) v u h a =
      (show nativeHochDeg31 t+r=n from by
        dsimp only [t]
        rw [nativeHochShapeAppend_deg31]
        change nativeHochDeg31 (nativeHochShapeOf31 v)+(p-1+nativeHochDeg31 (nativeHochShapeOf31 u))+r=n
        rw [nativeHochShapeOf_deg31,nativeHochShapeOf_deg31]
        exact h) ▸
          F x z t (nativeHochPureTensor31 t b) := by
  dsimp only
  let t := nativeHochShapeAppend31 (nativeHochShapeOf31 v) (.cons (z:=y) p (nativeHochShapeOf31 u))
  let b := nativeHochTupleAppend31 (nativeHochShapeOf31 v) (.cons (z:=y) p (nativeHochShapeOf31 u))
    (nativeHochValues31 v) (a,nativeHochValues31 u)
  have e : nativeHochDeg31 t+r=n := by
    dsimp only [t]
    rw [nativeHochShapeAppend_deg31]
    change nativeHochDeg31 (nativeHochShapeOf31 v)+(p-1+nativeHochDeg31 (nativeHochShapeOf31 u))+r=n
    rw [nativeHochShapeOf_deg31,nativeHochShapeOf_deg31]
    exact h
  have hw : nativeHochFill31 L t b=v.append (.cons a u) :=
    (nativeHochFillAppend31 (nativeHochShapeOf31 v) (.cons (z:=y) p (nativeHochShapeOf31 u))
      (nativeHochValues31 v) (a,nativeHochValues31 u)).trans
        (congrArg₂ Walk.append (nativeHochFill_values31 v) (congrArg (Walk.cons a) (nativeHochFill_values31 u)))
  have eh : (v.append (.cons a u)).deg+r=n := by
    rw [deg_append,deg_cons]
    exact h
  have ef : (nativeHochFill31 L t b).deg+r=n := by
    rw [nativeHochFill_deg31]
    exact e
  change nativeHochTerms_ofTensor31 F (v.append (.cons a u)) eh = _
  exact (term_congr (nativeHochTerms_ofTensor31 F) (ea:=eh) (eb:=ef) hw.symm).trans
    (nativeHochTerms_ofTensor_fill31 F t b e)

theorem nativeHochTensorInsertion31
    (F : NativeHochTensorCochains31 L (p+1)) (G : NativeHochTensorCochains31 L (q+1))
    (v : Walk L d z) (u : Walk L y d) (w : Walk L x y)
    (h : v.deg+u.deg+w.deg+(p+q+1)=n) :
    let j := u.deg+(q+1)
    let value : (L.hom y d).X j :=
      show (L.hom y d).X (u.deg+(q+1)) from
        (congrArg (·+(q+1)) (nativeHochShapeOf_deg31 u)) ▸
          G y d (nativeHochShapeOf31 u) (nativeHochPureTensor31 (nativeHochShapeOf31 u) (nativeHochValues31 u))
    let t := nativeHochShapeAppend31 (nativeHochShapeOf31 v) (.cons (z:=d) j (nativeHochShapeOf31 w))
    let b := nativeHochTupleAppend31 (nativeHochShapeOf31 v) (.cons (z:=d) j (nativeHochShapeOf31 w))
      (nativeHochValues31 v) (value,nativeHochValues31 w)
    insertionTerm31 (nativeHochTerms_ofTensor31 F) (nativeHochTerms_ofTensor31 G) v u w h =
      (show nativeHochDeg31 t+(p+1)=n from by
        dsimp only [t,j]
        rw [nativeHochShapeAppend_deg31]
        change nativeHochDeg31 (nativeHochShapeOf31 v)+(u.deg+(q+1)-1+nativeHochDeg31 (nativeHochShapeOf31 w))+(p+1)=n
        rw [nativeHochShapeOf_deg31,nativeHochShapeOf_deg31]
        omega) ▸
          F x z t (nativeHochPureTensor31 t b) := by
  dsimp only
  have hs : v.deg+(u.deg+(q+1)-1+w.deg)+(p+1)=n := by omega
  exact nativeHochTensorSlot31 (n:=n) F v w (nativeHochTerms_ofTensor31 G u rfl) hs

#print axioms nativeHochTensorSlot31
#print axioms nativeHochTensorInsertion31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
