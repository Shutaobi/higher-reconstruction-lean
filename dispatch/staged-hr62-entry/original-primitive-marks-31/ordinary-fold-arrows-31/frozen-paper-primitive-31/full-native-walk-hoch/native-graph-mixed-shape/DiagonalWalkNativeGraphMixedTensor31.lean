import HigherReconstruction.DiagonalWalkNativeGraphMixedShape31
import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31

/-! All-degree coefficient family of the original mixed graph term.
Every entry is still the original tensor of actual composable arrows.
Its extension is literally zero on both pure rails. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) (r : ℤ)
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 157000
local notation "B" => (Table.Graph.glue F)

abbrev NativeGraphMixedTensor31 :=
  ∀ (c : T) (b : S) (m : NativeGraphMixedShapeData31 c b),
    nativeHochTensor31 B (nativeGraphMixedShapeOfData31 F m) →ₗ[k]
      (M.hom c (F.obj b)).X (nativeHochDeg31 (nativeGraphMixedShapeOfData31 F m)+r)

def nativeGraphMixedTensorRestrict31 :
    NativeHochTensorCochains31 B r →ₗ[k] NativeGraphMixedTensor31 F r where
  toFun f c b m := f (.inr c) (.inl b) (nativeGraphMixedShapeOfData31 F m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nativeGraphMixedTensorImage31 (f : NativeGraphMixedTensor31 F r)
    {c : T} {b : S} (s : NativeHochShape31 (S ⊕ T) (.inr c) (.inl b))
    (m : NativeGraphMixedShapeData31 c b) (e : nativeGraphMixedShapeOfData31 F m=s) :
    nativeHochTensor31 B s →ₗ[k] (M.hom c (F.obj b)).X (nativeHochDeg31 s+r) := by
  subst s
  exact f c b m

def nativeGraphMixedTensorAt31 (f : NativeGraphMixedTensor31 F r)
    {c : T} {b : S} (s : NativeHochShape31 (S ⊕ T) (.inr c) (.inl b)) :
    nativeHochTensor31 B s →ₗ[k] (M.hom c (F.obj b)).X (nativeHochDeg31 s+r) := by
  classical
  exact if h : ∃ m, nativeGraphMixedShapeOfData31 F m=s then
    nativeGraphMixedTensorImage31 F r f s (Classical.choose h) (Classical.choose_spec h)
    else 0

def nativeGraphMixedTensorExtend31 (f : NativeGraphMixedTensor31 F r) :
    NativeHochTensorCochains31 B r
  | .inl _,.inl _,_ => 0
  | .inl _,.inr _,_ => 0
  | .inr _,.inl _,s => nativeGraphMixedTensorAt31 F r f s
  | .inr _,.inr _,_ => 0

theorem nativeGraphMixedTensorAt_image31 (f : NativeGraphMixedTensor31 F r)
    {c : T} {b : S} (m : NativeGraphMixedShapeData31 c b) :
    nativeGraphMixedTensorAt31 F r f (nativeGraphMixedShapeOfData31 F m)=f c b m := by
  classical
  let s := nativeGraphMixedShapeOfData31 F m
  have h : ∃ n, nativeGraphMixedShapeOfData31 F n=s := ⟨m,rfl⟩
  change nativeGraphMixedTensorAt31 F r f s=_
  rw [nativeGraphMixedTensorAt31,dif_pos h]
  let n := Classical.choose h
  have e : nativeGraphMixedShapeOfData31 F n=nativeGraphMixedShapeOfData31 F m := Classical.choose_spec h
  have he : n=m := nativeGraphMixedShapeOfData_injective31 F e
  have read (n : NativeGraphMixedShapeData31 c b) (hn : n=m)
      (e' : nativeGraphMixedShapeOfData31 F n=s) :
      nativeGraphMixedTensorImage31 F r f s n e'=f c b m := by
    subst n
    rfl
  exact read n he e

theorem nativeGraphMixedTensorRestrict_extend31 (f : NativeGraphMixedTensor31 F r) :
    nativeGraphMixedTensorRestrict31 F r (nativeGraphMixedTensorExtend31 F r f)=f := by
  funext c b m
  exact nativeGraphMixedTensorAt_image31 F r f m

theorem nativeGraphMixedTensorExtend_left31 (f : NativeGraphMixedTensor31 F r)
    {a b : S} (s : NativeHochShape31 (S ⊕ T) (.inl a) (.inl b)) :
    nativeGraphMixedTensorExtend31 F r f (.inl a) (.inl b) s=0 := rfl

theorem nativeGraphMixedTensorExtend_right31 (f : NativeGraphMixedTensor31 F r)
    {a b : T} (s : NativeHochShape31 (S ⊕ T) (.inr a) (.inr b)) :
    nativeGraphMixedTensorExtend31 F r f (.inr a) (.inr b) s=0 := rfl

#print axioms nativeGraphMixedTensorRestrict31
#print axioms nativeGraphMixedTensorRestrict_extend31
#print axioms nativeGraphMixedTensorExtend_left31
#print axioms nativeGraphMixedTensorExtend_right31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
