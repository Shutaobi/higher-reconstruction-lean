import HigherReconstruction.DiagonalWalkCoeffs

/-! Each actual native Walk is exactly a typed sequence of composable
labels and a tuple of homogeneous inputs. The empty tuple is retained,
with no bound on length or on the integer grades. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S}
variable {x y z : S} {q r n : ℤ}
set_option maxHeartbeats 1110000
set_option synthInstance.maxHeartbeats 135000

inductive NativeHochShape31 (S : Type w) : S → S → Type w
  | nil (x : S) : NativeHochShape31 S x x
  | cons {x y z : S} (p : ℤ) (u : NativeHochShape31 S x y) : NativeHochShape31 S x z

def nativeHochLength31 (t : NativeHochShape31 S x y) : ℕ :=
  NativeHochShape31.rec (motive:=fun _ _ => ℕ) 0 (fun _ _ n => n+1) t

def nativeHochDeg31 (t : NativeHochShape31 S x y) : ℤ :=
  NativeHochShape31.rec (motive:=fun _ _ => ℤ) 0 (fun p _ d => p-1+d) t

def nativeHochTuple31 (L : Table.{u,v,w} k S) (t : NativeHochShape31 S x y) : Type v :=
  NativeHochShape31.rec (motive:=fun _ _ => Type v) PUnit
    (fun {y z} p _ Tail => (L.hom y z).X p × Tail) t

def nativeHochFill31 (L : Table.{u,v,w} k S) (t : NativeHochShape31 S x y) :
    nativeHochTuple31 L t → Walk L x y :=
  NativeHochShape31.rec (motive:=fun y t => nativeHochTuple31 L t → Walk L x y)
    (fun _ => .nil x) (fun _ _ ih a => .cons a.1 (ih a.2)) t

theorem nativeHochFill_deg31 (t : NativeHochShape31 S x y) (a : nativeHochTuple31 L t) :
    (nativeHochFill31 L t a).deg=nativeHochDeg31 t := by
  induction t with
  | nil => rfl
  | cons p t ih => exact congrArg (fun r => p-1+r) (ih a.2)

def nativeHochShapeOf31 (w : Walk L x y) : NativeHochShape31 S x y :=
  Walk.rec (motive:=fun y _ => NativeHochShape31 S x y)
    (.nil x) (fun {_ z p} _ _ ih => .cons (z:=z) p ih) w

def nativeHochValues31 (w : Walk L x y) : nativeHochTuple31 L (nativeHochShapeOf31 w) :=
  Walk.rec (motive:=fun _ w => nativeHochTuple31 L (nativeHochShapeOf31 w))
    PUnit.unit (fun a _ ih => (a,ih)) w

theorem nativeHochFill_values31 (w : Walk L x y) :
    nativeHochFill31 L (nativeHochShapeOf31 w) (nativeHochValues31 w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Walk.cons a) ih

def nativeHochShapeTupleEquiv31 (L : Table.{u,v,w} k S) (x y : S) :
    Walk L x y ≃ (Σ t : NativeHochShape31 S x y, nativeHochTuple31 L t) where
  toFun w := ⟨nativeHochShapeOf31 w,nativeHochValues31 w⟩
  invFun t := nativeHochFill31 L t.1 t.2
  left_inv := nativeHochFill_values31
  right_inv a := by
    rcases a with ⟨t,a⟩
    induction t with
    | nil => cases a;rfl
    | @cons y z p t ih =>
        let prepend := fun b : (Σ t : NativeHochShape31 S x y, nativeHochTuple31 L t) =>
          (⟨NativeHochShape31.cons (z:=z) p b.1,(a.1,b.2)⟩ :
            Σ t : NativeHochShape31 S x z, nativeHochTuple31 L t)
        exact congrArg prepend (ih a.2)

#print axioms nativeHochFill_deg31
#print axioms nativeHochFill_values31
#print axioms nativeHochShapeTupleEquiv31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
