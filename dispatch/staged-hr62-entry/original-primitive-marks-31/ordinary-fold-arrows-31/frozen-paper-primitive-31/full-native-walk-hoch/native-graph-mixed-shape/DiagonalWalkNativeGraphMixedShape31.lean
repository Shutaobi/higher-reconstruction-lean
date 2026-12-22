import HigherReconstruction.DiagonalWalkNativeHochTensorMap31
import HigherReconstruction.DiagonalGraphTable

/-! Recover the precise homogeneous shape of a mixed graph word. The
output retains both original rails, both seam labels and its grading.
A word which has crossed back into the forbidden quadrant is rejected. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 149000

structure NativeGraphMixedShapeData31 (c : T) (b : S) where
  srcSeam : T
  tarSeam : S
  seamDeg : ℤ
  leftShape : NativeHochShape31 S tarSeam b
  rightShape : NativeHochShape31 T c srcSeam

def NativeGraphMixedShapeData31.cons {c : T} {a b : S}
    (p : ℤ) (s : NativeGraphMixedShapeData31 c a) : NativeGraphMixedShapeData31 c b :=
  ⟨s.srcSeam,s.tarSeam,s.seamDeg,.cons p s.leftShape,s.rightShape⟩

variable (F : L.Embedding M) {c d : T} {a b : S}

def nativeGraphMixedShape31 (v : NativeHochShape31 S a b) (p : ℤ)
    (z : NativeHochShape31 T c d) : NativeHochShape31 (S ⊕ T) (.inr c) (.inl b) :=
  NativeHochShape31.rec (motive:=fun b _ => NativeHochShape31 (S ⊕ T) (.inr c) (.inl b))
    (.cons p (nativeHochShapeMap31 (Table.Graph.right F) z))
    (fun {_ b} q _ ih => .cons (z:=.inl b) q ih) v

def nativeGraphMixedShapeOfData31 (m : NativeGraphMixedShapeData31 c b) :
    NativeHochShape31 (S ⊕ T) (.inr c) (.inl b) :=
  nativeGraphMixedShape31 F m.leftShape m.seamDeg m.rightShape

def NativeGraphMixedShapeState31 (c : T) : S ⊕ T → Type (max w t)
  | .inl b => Option (NativeGraphMixedShapeData31 c b)
  | .inr d => ULift.{w} (Option (NativeHochShape31 T c d))

def nativeGraphMixedShapeView31 {x : S ⊕ T}
    (s : NativeHochShape31 (S ⊕ T) (.inr c) x) : NativeGraphMixedShapeState31 c x :=
  NativeHochShape31.rec (motive:=fun x _ => NativeGraphMixedShapeState31 c x)
    (ULift.up (some (.nil c))) (fun {y z} p _ ih => by
      cases y <;> cases z
      · exact ih.map (NativeGraphMixedShapeData31.cons p)
      · exact ULift.up none
      · exact ih.down.map (fun u => ⟨_,_,p,.nil _,u⟩)
      · exact ULift.up (ih.down.map (NativeHochShape31.cons p))) s

theorem nativeGraphMixedShapeView_right31 (z : NativeHochShape31 T c d) :
    (nativeGraphMixedShapeView31 (nativeHochShapeMap31 (Table.Graph.right F) z)).down=some z := by
  induction z with
  | nil => rfl
  | cons p z ih => exact congrArg (Option.map (NativeHochShape31.cons p)) ih

theorem nativeGraphMixedShapeView_read31 (v : NativeHochShape31 S a b) (p : ℤ)
    (z : NativeHochShape31 T c d) :
    nativeGraphMixedShapeView31 (nativeGraphMixedShape31 F v p z)=some ⟨d,a,p,v,z⟩ := by
  induction v with
  | nil => exact congrArg (Option.map (fun u => ⟨d,a,p,.nil a,u⟩))
      (nativeGraphMixedShapeView_right31 F z)
  | cons q v ih => exact congrArg (Option.map (NativeGraphMixedShapeData31.cons q)) ih

theorem nativeGraphMixedShapeOfData_injective31 :
    Function.Injective (nativeGraphMixedShapeOfData31 F (c:=c) (b:=b)) := by
  intro m n h
  have hm : nativeGraphMixedShapeView31 (nativeGraphMixedShapeOfData31 F m)=some m := by
    cases m
    exact nativeGraphMixedShapeView_read31 F _ _ _
  have hn : nativeGraphMixedShapeView31 (nativeGraphMixedShapeOfData31 F n)=some n := by
    cases n
    exact nativeGraphMixedShapeView_read31 F _ _ _
  exact Option.some.inj (hm.symm.trans ((congrArg nativeGraphMixedShapeView31 h).trans hn))

theorem nativeGraphMixedShape_deg31 (v : NativeHochShape31 S a b) (p : ℤ)
    (z : NativeHochShape31 T c d) :
    nativeHochDeg31 (nativeGraphMixedShape31 F v p z)=nativeHochDeg31 v+(p-1+nativeHochDeg31 z) := by
  induction v with
  | nil =>
      change p-1+nativeHochDeg31 (nativeHochShapeMap31 (Table.Graph.right F) z)=
        0+(p-1+nativeHochDeg31 z)
      rw [nativeHochShapeMap_deg31,zero_add]
  | cons q v ih =>
      change q-1+nativeHochDeg31 (nativeGraphMixedShape31 F v p z)=
        q-1+nativeHochDeg31 v+(p-1+nativeHochDeg31 z)
      rw [ih,add_assoc]

#print axioms nativeGraphMixedShapeView_right31
#print axioms nativeGraphMixedShapeView_read31
#print axioms nativeGraphMixedShapeOfData_injective31
#print axioms nativeGraphMixedShape_deg31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
