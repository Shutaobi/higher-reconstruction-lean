import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21
import HigherReconstruction.DiagonalKellerNativeHochBarSideUnaryFaces21

/-! Arity of terms in the actual exterior bar differential. A side
unary preserves the literal shape length, a side merge removes exactly
one slot, and a last-view append adds exactly one slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem nativeKellerBarLastAppend_length21 {x a y : S} (v : NativeHochShape31 S a y) (p : ℤ) :
    nativeHochLength31 (nativeHochShapeAppend31 v (.cons (z:=a) p (.nil x))) =
      nativeHochLength31 v+1 := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    change nativeHochLength31 (nativeHochShapeAppend31 v (.cons p (.nil x)))+1 =
      (nativeHochLength31 v+1)+1
    exact congrArg (·+1) ih

theorem nativeKellerBarSideUnaryFaces_arity21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) : ∀ (d : ℤ) (f : NativeKellerBarSideFace21 N s),
      f ∈ nativeKellerBarSideUnaryFaces21 N s d →
      nativeHochLength31 f.target=nativeHochLength31 s := by
  induction s with
  | nil =>
    intro d f hf
    simp [nativeKellerBarSideUnaryFaces21] at hf
  | @cons y z p s ih =>
    intro d f hf
    rw [nativeKellerBarSideUnaryFaces_cons21] at hf
    rcases List.mem_cons.mp hf with he | he
    · subst f
      rfl
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
      change nativeHochLength31 g.target+1 = nativeHochLength31 s+1
      exact congrArg (·+1) (ih (d+(p-1)) g hg)

theorem nativeKellerSidePairFace_arity21 (N : Table.{u,max u v,w} k S) {x y : S}
    {s : NativeHochShape31 S x y} (J : NativeKellerSidePairSite21 s) :
    ∀ d : ℤ, nativeHochLength31 (nativeKellerSidePairFace21 N J d).target+1=nativeHochLength31 s := by
  induction J with
  | head s p j =>
    intro d
    rfl
  | @tail y z s p J ih =>
    intro d
    change (nativeHochLength31 (nativeKellerSidePairFace21 N J (d+(p-1))).target+1)+1 =
      nativeHochLength31 s+1
    exact congrArg (·+1) (ih (d+(p-1)))

theorem nativeKellerBarSideMergeFaces_arity21 (N : Table.{u,max u v,w} k S) {x y : S}
    (s : NativeHochShape31 S x y) (d : ℤ) (f : NativeKellerBarSideFace21 N s)
    (hf : f ∈ nativeKellerBarSideMergeFaces21 N s d) :
    nativeHochLength31 f.target+1=nativeHochLength31 s := by
  rw [← nativeKellerSidePairSites_faces21 N s d] at hf
  obtain ⟨J,_,rfl⟩ := List.mem_map.mp hf
  exact nativeKellerSidePairFace_arity21 N J d

#print axioms nativeKellerBarLastAppend_length21
#print axioms nativeKellerBarSideUnaryFaces_arity21
#print axioms nativeKellerSidePairFace_arity21
#print axioms nativeKellerBarSideMergeFaces_arity21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
