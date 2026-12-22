import HigherReconstruction.DiagonalWalkNativeHochTensorMapBij31
import HigherReconstruction.DiagonalGraphTable

/-! The two pure shape inclusions in the actual triangular graph
are injective. This permits their coefficient extensions without
making a noncanonical choice at an input of the original rail. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable (F : L.Embedding M) {a b : S} {c d : T} {x : S ⊕ T}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 149000

def NativeGraphLeftShapeTarget31 (a : S) : S ⊕ T → Type w
  | .inl b => Option (NativeHochShape31 S a b)
  | .inr _ => PUnit

def NativeGraphRightShapeTarget31 (c : T) : S ⊕ T → Type t
  | .inl _ => PUnit
  | .inr d => Option (NativeHochShape31 T c d)

def nativeGraphLeftShapeView31 (s : NativeHochShape31 (S ⊕ T) (.inl a) x) :
    NativeGraphLeftShapeTarget31 (T:=T) a x :=
  NativeHochShape31.rec (motive:=fun x _ => NativeGraphLeftShapeTarget31 (T:=T) a x)
    (some (.nil a)) (fun {y z} p _ ih => by
      cases y <;> cases z
      · exact ih.map (NativeHochShape31.cons p)
      · exact PUnit.unit
      · exact none
      · exact PUnit.unit) s

def nativeGraphRightShapeView31 (s : NativeHochShape31 (S ⊕ T) (.inr c) x) :
    NativeGraphRightShapeTarget31 (S:=S) c x :=
  NativeHochShape31.rec (motive:=fun x _ => NativeGraphRightShapeTarget31 (S:=S) c x)
    (some (.nil c)) (fun {y z} p _ ih => by
      cases y <;> cases z
      · exact PUnit.unit
      · exact none
      · exact PUnit.unit
      · exact ih.map (NativeHochShape31.cons p)) s

theorem nativeGraphLeftShapeView_map31 (s : NativeHochShape31 S a b) :
    nativeGraphLeftShapeView31 (nativeHochShapeMap31 (Table.Graph.left F) s)=some s := by
  induction s with
  | nil => rfl
  | cons p s ih => exact congrArg (Option.map (NativeHochShape31.cons p)) ih

theorem nativeGraphRightShapeView_map31 (s : NativeHochShape31 T c d) :
    nativeGraphRightShapeView31 (nativeHochShapeMap31 (Table.Graph.right F) s)=some s := by
  induction s with
  | nil => rfl
  | cons p s ih => exact congrArg (Option.map (NativeHochShape31.cons p)) ih

theorem nativeGraphLeftShapeMap_injective31 :
    Function.Injective (nativeHochShapeMap31 (Table.Graph.left F) (x:=a) (y:=b)) := by
  intro s u e
  exact Option.some.inj ((nativeGraphLeftShapeView_map31 F s).symm.trans
    ((congrArg nativeGraphLeftShapeView31 e).trans (nativeGraphLeftShapeView_map31 F u)))

theorem nativeGraphRightShapeMap_injective31 :
    Function.Injective (nativeHochShapeMap31 (Table.Graph.right F) (x:=c) (y:=d)) := by
  intro s u e
  exact Option.some.inj ((nativeGraphRightShapeView_map31 F s).symm.trans
    ((congrArg nativeGraphRightShapeView31 e).trans (nativeGraphRightShapeView_map31 F u)))

def nativeHochTensorReindex31 (L : Table.{u,max u v,w} k S) {s u : NativeHochShape31 S a b}
    (e : s=u) : nativeHochTensor31 L s ≃ₗ[k] nativeHochTensor31 L u := by
  subst u
  exact LinearEquiv.refl _ _

#print axioms nativeGraphLeftShapeMap_injective31
#print axioms nativeGraphRightShapeMap_injective31
#print axioms nativeHochTensorReindex31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
