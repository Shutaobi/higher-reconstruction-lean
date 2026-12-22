import HigherReconstruction.DiagonalGraphTable
import HigherReconstruction.DiagonalWalk

/-! Recover the literal pure left/right word of the original graph,
without changing an object label or using cohomological information.
A crossed path is not silently projected onto a pure one. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable (F : L.Embedding M) {a b : S} {c d : T} {x : S ⊕ T}
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 148000

def NativeGraphLeftTarget31 (a : S) : S ⊕ T → Type (max v w)
  | .inl b => Option (Walk L a b)
  | .inr _ => PUnit

def NativeGraphRightTarget31 (c : T) : S ⊕ T → Type (max v t)
  | .inl _ => PUnit
  | .inr d => Option (Walk M c d)

def nativeGraphLeftView31 (w : Walk (Table.Graph.glue F) (.inl a) x) :
    NativeGraphLeftTarget31 (L:=L) (T:=T) a x :=
  Walk.rec (motive:=fun x _ => NativeGraphLeftTarget31 (L:=L) (T:=T) a x)
    (some (.nil a)) (fun {y z} _ b _ ih => by
      cases y <;> cases z
      · exact ih.map (Walk.cons b)
      · exact PUnit.unit
      · exact none
      · exact PUnit.unit) w

def nativeGraphRightView31 (w : Walk (Table.Graph.glue F) (.inr c) x) :
    NativeGraphRightTarget31 (M:=M) (S:=S) c x :=
  Walk.rec (motive:=fun x _ => NativeGraphRightTarget31 (M:=M) (S:=S) c x)
    (some (.nil c)) (fun {y z} _ b _ ih => by
      cases y <;> cases z
      · exact PUnit.unit
      · exact none
      · exact PUnit.unit
      · exact ih.map (Walk.cons b)) w

theorem nativeGraphLeftView_map31 (w : Walk L a b) :
    nativeGraphLeftView31 F (w.map (Table.Graph.left F))=some w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Option.map (Walk.cons a)) ih

theorem nativeGraphRightView_map31 (w : Walk M c d) :
    nativeGraphRightView31 F (w.map (Table.Graph.right F))=some w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Option.map (Walk.cons a)) ih

#print axioms nativeGraphLeftView_map31
#print axioms nativeGraphRightView_map31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
