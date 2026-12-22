import HigherReconstruction.DiagonalWalkNativeHochTensor31

/-! The exact last-slot view of the original dependent shape. A
nonempty shape is the same printed prefix followed by a singleton;
the dependent index is that original append, not a new word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe w
variable {S : Type w}

inductive NativeHochLastView21 (x : S) : {y : S} → NativeHochShape31 S x y → Type w
  | nil : NativeHochLastView21 x (.nil x)
  | last {a y : S} (v : NativeHochShape31 S a y) (p : ℤ) :
      NativeHochLastView21 x (nativeHochShapeAppend31 v (.cons (z:=a) p (.nil x)))

def nativeHochLastViewPrepend21 {x y z : S} (p : ℤ) {s : NativeHochShape31 S x y}
    (h : NativeHochLastView21 x s) : NativeHochLastView21 x (.cons (z:=z) p s) := by
  cases h with
  | nil => exact .last (.nil z) p
  | last v j => exact .last (.cons (z:=z) p v) j

def nativeHochLastView21 {x y : S} (s : NativeHochShape31 S x y) : NativeHochLastView21 x s :=
  NativeHochShape31.rec
    (motive:=fun _ t => NativeHochLastView21 x t)
    .nil (fun {_ z} p _ h => nativeHochLastViewPrepend21 (z:=z) p h) s

theorem nativeHochLastView_append21 {a y : S} (v : NativeHochShape31 S a y) (x : S) (p : ℤ) :
    nativeHochLastView21 (nativeHochShapeAppend31 v (.cons (z:=a) p (.nil x))) =
      NativeHochLastView21.last (x:=x) v p := by
  induction v with
  | nil => rfl
  | @cons b z j v ih =>
    exact congrArg (nativeHochLastViewPrepend21 (z:=z) j) ih

#print axioms nativeHochLastView21
#print axioms nativeHochLastView_append21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
