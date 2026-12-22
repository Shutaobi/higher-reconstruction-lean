import HigherReconstruction.DiagonalWalkNativeHochShape31

/-! The exact tuples concatenate along the typed shape boundary.
Separately-linear tuple functions read linearly in every inserted
slot, including an arbitrary original prefix and suffix. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w b
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {V : Type b} [AddCommGroup V] [Module k V]
variable {x y z d : S} {p : ℤ}
set_option maxHeartbeats 1330000
set_option synthInstance.maxHeartbeats 148000

def nativeHochShapeAppend31 (v : NativeHochShape31 S y z)
    (u : NativeHochShape31 S x y) : NativeHochShape31 S x z :=
  NativeHochShape31.rec (motive:=fun z _ => NativeHochShape31 S x z)
    u (fun p _ ih => .cons p ih) v

def nativeHochTupleAppend31 (v : NativeHochShape31 S y z) (u : NativeHochShape31 S x y) :
    nativeHochTuple31 L v → nativeHochTuple31 L u →
      nativeHochTuple31 L (nativeHochShapeAppend31 v u) :=
  NativeHochShape31.rec (motive:=fun z v => nativeHochTuple31 L v →
    nativeHochTuple31 L u → nativeHochTuple31 L (nativeHochShapeAppend31 v u))
    (fun _ b => b) (fun _ _ ih a b => (a.1,ih a.2 b)) v

theorem nativeHochShapeAppend_deg31 (v : NativeHochShape31 S y z) (u : NativeHochShape31 S x y) :
    nativeHochDeg31 (nativeHochShapeAppend31 v u)=nativeHochDeg31 v+nativeHochDeg31 u := by
  induction v with
  | nil => exact (zero_add _).symm
  | cons p v ih =>
      change p-1+nativeHochDeg31 (nativeHochShapeAppend31 v u) =
        (p-1+nativeHochDeg31 v)+nativeHochDeg31 u
      exact (congrArg (p-1+·) ih).trans (add_assoc _ _ _).symm

theorem nativeHochFillAppend31 (v : NativeHochShape31 S y z) (u : NativeHochShape31 S x y)
    (a : nativeHochTuple31 L v) (b : nativeHochTuple31 L u) :
    nativeHochFill31 L (nativeHochShapeAppend31 v u) (nativeHochTupleAppend31 v u a b) =
      (nativeHochFill31 L v a).append (nativeHochFill31 L u b) := by
  induction v with
  | nil => rfl
  | cons p v ih => exact congrArg (Walk.cons a.1) (ih a.2)

def NativeHochTupleLinear31 (L : Table.{u,v,w} k S) (t : NativeHochShape31 S x y) :
    (nativeHochTuple31 L t → V) → Prop :=
  NativeHochShape31.rec (motive:=fun _ t => (nativeHochTuple31 L t → V) → Prop) (fun _ => True)
    (fun {y z} p t ih f =>
      (∀ b : nativeHochTuple31 L t, ∃ M : (L.hom y z).X p →ₗ[k] V, ∀ a, f (a,b)=M a) ∧
        ∀ a : (L.hom y z).X p, ih (fun b => f (a,b))) t

theorem nativeHochTupleLinear_slot31 (v : NativeHochShape31 S y z) (u : NativeHochShape31 S x d)
    (b : nativeHochTuple31 L u) :
    ∀ (a : nativeHochTuple31 L v)
      (f : nativeHochTuple31 L (nativeHochShapeAppend31 v (.cons (z:=y) p u)) → V),
      NativeHochTupleLinear31 L (nativeHochShapeAppend31 v (.cons (z:=y) p u)) f →
        ∃ M : (L.hom d y).X p →ₗ[k] V,
          ∀ c, f (nativeHochTupleAppend31 v (.cons (z:=y) p u) a (c,b))=M c := by
  induction v with
  | nil =>
      intro a f hf
      exact hf.1 b
  | cons q v ih =>
      intro a f hf
      exact ih a.2 (fun b => f (a.1,b)) (hf.2 a.1)

#print axioms nativeHochShapeAppend_deg31
#print axioms nativeHochFillAppend31
#print axioms nativeHochTupleLinear_slot31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
