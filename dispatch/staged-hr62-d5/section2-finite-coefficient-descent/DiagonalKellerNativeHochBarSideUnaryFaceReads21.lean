import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21

/-! Each entry of the actual finite unary roster reads on the same
pure input as the original tensor with just the selected letter
replaced by its signed unary differential. A proof records the
exact changed tuple and retains the already defined face map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
open scoped TensorProduct

universe u v w
variable {k : Type u} [Field k] {S : Type w}

structure NativeKellerSideFaceRead21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) (t : nativeHochTuple31 N s) where
  face : NativeKellerBarSideFace21 N s
  values : nativeHochTuple31 N face.target
  read : face.linear (nativeHochPureTensor31 (L:=N) s t) = nativeHochPureTensor31 (L:=N) face.target values

def nativeKellerSideFaceReadPrepend21 (N : Table.{u,max u v,w} k S) {x y z : S} {p : ℤ}
    {s : NativeHochShape31 S x y} {t : nativeHochTuple31 N s} (a : (N.hom y z).X p)
    (J : NativeKellerSideFaceRead21 N s t) :
    NativeKellerSideFaceRead21 N (.cons (z:=z) p s) (a,t) where
  face := nativeKellerBarSideFacePrepend21 N (z:=z) p J.face
  values := (a,J.values)
  read := (nativeKellerBarSideFacePrepend_pure21 N J.face a t).trans
    (congrArg (fun Y : nativeHochTensor31 N J.face.target => a ⊗ₜ[k] Y) J.read)

def nativeKellerSideUnaryHeadRead21 (N : Table.{u,max u v,w} k S) {x y z : S} {p : ℤ}
    (s : NativeHochShape31 S x y) (d : ℤ) (a : (N.hom y z).X p) (t : nativeHochTuple31 N s) :
    NativeKellerSideFaceRead21 N (.cons (z:=z) p s) (a,t) where
  face := nativeKellerBarSideUnaryHead21 N (z:=z) s d p
  values := (-twist d ((N.hom y z).d p a),t)
  read := nativeKellerBarSideUnaryHead_pure21 N s d a t

def nativeKellerSideUnaryReads21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) :
    ∀ (t : nativeHochTuple31 N s) (d : ℤ), List (NativeKellerSideFaceRead21 N s t) :=
  NativeHochShape31.rec
    (motive:=fun _ s => ∀ (t : nativeHochTuple31 N s) (_ : ℤ), List (NativeKellerSideFaceRead21 N s t))
    (fun _ _ => [])
    (fun {y z} p s ih t d =>
      nativeKellerSideUnaryHeadRead21 N s d (show (N.hom y z).X p from t.1) t.2 ::
        (ih t.2 (d+(p-1))).map (fun J => nativeKellerSideFaceReadPrepend21 N t.1 J)) s

theorem nativeKellerSideUnaryReads_cons21 (N : Table.{u,max u v,w} k S) {x y z : S} {p : ℤ}
    (s : NativeHochShape31 S x y) (a : (N.hom y z).X p) (t : nativeHochTuple31 N s) (d : ℤ) :
    nativeKellerSideUnaryReads21 N (.cons (z:=z) p s) (a,t) d =
      nativeKellerSideUnaryHeadRead21 N s d a t ::
        (nativeKellerSideUnaryReads21 N s t (d+(p-1))).map (fun J => nativeKellerSideFaceReadPrepend21 N a J) :=
  rfl

theorem nativeKellerSideUnaryReads_faces21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ∀ (t : nativeHochTuple31 N s) (d : ℤ),
      (nativeKellerSideUnaryReads21 N s t d).map (fun J => J.face) = nativeKellerBarSideUnaryFaces21 N s d := by
  induction s with
  | nil =>
    intro t d
    rfl
  | @cons y z p s ih =>
    intro t d
    let a : (N.hom y z).X p := t.1
    let b : nativeHochTuple31 N s := t.2
    change (nativeKellerSideUnaryReads21 N (.cons (z:=z) p s) (a,b) d).map (fun J => J.face) =
      nativeKellerBarSideUnaryFaces21 N (.cons (z:=z) p s) d
    rw [nativeKellerSideUnaryReads_cons21,nativeKellerBarSideUnaryFaces_cons21,List.map_cons,List.map_map]
    have hh := congrArg (List.map (nativeKellerBarSideFacePrepend21 N (z:=z) p)) (ih b (d+(p-1)))
    rw [List.map_map] at hh
    exact congrArg (fun R => nativeKellerBarSideUnaryHead21 N (z:=z) s d p :: R) hh

#print axioms nativeKellerSideFaceReadPrepend21
#print axioms nativeKellerSideUnaryHeadRead21
#print axioms nativeKellerSideUnaryReads_faces21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
