import HigherReconstruction.DiagonalWalkNativeHochTuple31

/-! The native single-slot notion of multilinearity is exactly
multilinearity on every ordinary composable homogeneous tuple.
No restriction to positive arities or a bounded range of grades. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p r n : ℤ}
set_option maxHeartbeats 1530000
set_option synthInstance.maxHeartbeats 155000

theorem nativeHochShapeOf_deg31 (w : Walk L x y) : nativeHochDeg31 (nativeHochShapeOf31 w)=w.deg :=
  (nativeHochFill_deg31 _ (nativeHochValues31 w)).symm.trans (congrArg Walk.deg (nativeHochFill_values31 w))

theorem nativeHochAppendOnePrefix31 (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x d) :
    v.append (.cons a u)=(v.append (.cons a (.nil d))).append u := by
  induction v with
  | nil => rfl
  | cons b v ih => exact congrArg (Walk.cons b) ih

theorem nativeHochTupleForwardPrefix31 {f : TermsAt L r} (hf : Multilinear f)
    (t : NativeHochShape31 S x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+nativeHochDeg31 t+r=n),
      NativeHochTupleLinear31 L t (fun a => f (n:=n) (v.append (nativeHochFill31 L t a))
        (by rw [deg_append,nativeHochFill_deg31];exact h)) := by
  induction t with
  | nil =>
      intro z v h
      trivial
  | @cons d y q t ih =>
      intro z v h
      have hh : v.deg+(q-1+nativeHochDeg31 t)+r=n := h
      constructor
      · intro b
        let u := nativeHochFill31 L t b
        have e : v.deg+(q-1+u.deg)+r=n := by
          change v.deg+(q-1+(nativeHochFill31 L t b).deg)+r=n
          rw [nativeHochFill_deg31]
          exact hh
        obtain ⟨M,hM⟩ := hf (p:=q) (n:=n) v u e
        exact ⟨M,fun a => hM a⟩
      · intro a
        let v' := v.append (.cons a (.nil d))
        have e : v'.deg+nativeHochDeg31 t+r=n := by
          change (v.append (.cons a (.nil d))).deg+nativeHochDeg31 t+r=n
          rw [deg_append,deg_cons,deg_nil]
          omega
        let A := fun b : nativeHochTuple31 L t => f (n:=n) (v.append (.cons a (nativeHochFill31 L t b)))
          (by rw [deg_append,deg_cons,nativeHochFill_deg31];exact hh)
        let B := fun b : nativeHochTuple31 L t => f (n:=n) (v'.append (nativeHochFill31 L t b))
          (by rw [deg_append,nativeHochFill_deg31];exact e)
        have hAB : A=B := funext fun b => term_congr f (nativeHochAppendOnePrefix31 v a (nativeHochFill31 L t b))
        change NativeHochTupleLinear31 L t A
        rw [hAB]
        exact ih v' e

def NativeHochAllTupleLinear31 (f : TermsAt L r) : Prop :=
  ∀ {x y : S} {n : ℤ} (t : NativeHochShape31 S x y) (h : nativeHochDeg31 t+r=n),
    NativeHochTupleLinear31 L t (fun a => f (n:=n) (nativeHochFill31 L t a)
      (by rw [nativeHochFill_deg31];exact h))

theorem nativeHochTupleLinear_iff31 (f : TermsAt L r) :
    Multilinear f ↔ NativeHochAllTupleLinear31 f := by
  constructor
  · intro hf x y n t h
    exact nativeHochTupleForwardPrefix31 (n:=n) hf t (.nil y) (by rw [deg_nil,zero_add];exact h)
  · intro H x y z d p n v u h
    let V := nativeHochShapeOf31 v
    let U := nativeHochShapeOf31 u
    let s := nativeHochShapeAppend31 V (.cons (z:=y) p U)
    have e : nativeHochDeg31 s+r=n := by
      change nativeHochDeg31 (nativeHochShapeAppend31 V (.cons (z:=y) p U))+r=n
      rw [nativeHochShapeAppend_deg31]
      change nativeHochDeg31 V+(p-1+nativeHochDeg31 U)+r=n
      rw [show nativeHochDeg31 V=v.deg from nativeHochShapeOf_deg31 v,
          show nativeHochDeg31 U=u.deg from nativeHochShapeOf_deg31 u]
      exact h
    let g := fun a : nativeHochTuple31 L s => f (n:=n) (nativeHochFill31 L s a)
      (by rw [nativeHochFill_deg31];exact e)
    obtain ⟨M,hM⟩ := nativeHochTupleLinear_slot31 (p:=p) V U (nativeHochValues31 u)
      (nativeHochValues31 v) g (H s e)
    refine ⟨M,fun a => ?_⟩
    have ew : nativeHochFill31 L s (nativeHochTupleAppend31 V (.cons (z:=y) p U)
        (nativeHochValues31 v) (a,nativeHochValues31 u))=v.append (.cons a u) :=
      (nativeHochFillAppend31 V (.cons (z:=y) p U) (nativeHochValues31 v) (a,nativeHochValues31 u)).trans
        (congrArg₂ Walk.append (nativeHochFill_values31 v) (congrArg (Walk.cons a) (nativeHochFill_values31 u)))
    exact (term_congr f ew.symm).trans (hM a)

#print axioms nativeHochShapeOf_deg31
#print axioms nativeHochTupleForwardPrefix31
#print axioms nativeHochTupleLinear_iff31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
