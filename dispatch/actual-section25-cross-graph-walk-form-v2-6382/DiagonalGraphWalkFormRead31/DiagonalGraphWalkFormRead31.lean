import HigherReconstruction.DiagonalGraphWalkFormClassify31

/-! Read the classifier on the actual pure and single-crossing
constructors. These rules retain the exact original word and its
letters; they do not identify unrelated forms by arity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
variable (F : L.Embedding M)

theorem classifyWalkForm_pureLeft31 {x y : S} (W : Table.Walk L x y) :
    (classifyWalkForm31 F (W.map (left F))).val = WalkForm31.pureLeft (F:=F) W := by
  induction W with
  | nil => rfl
  | @cons y z p c U ih =>
    exact congrArg (fun d : WalkForm31 F (.inl x) (.inl y) =>
      (WalkForm31.prepend31 F (p:=p) ((left F).push y z p c) d).val) ih

theorem classifyWalkForm_pureRight31 {x y : T} (W : Table.Walk M x y) :
    (classifyWalkForm31 F (W.map (right F))).val = WalkForm31.pureRight (F:=F) W := by
  induction W with
  | nil => rfl
  | @cons y z p c U ih =>
    exact congrArg (fun d : WalkForm31 F (.inr x) (.inr y) =>
      (WalkForm31.prepend31 F (p:=p) ((right F).push y z p c) d).val) ih

theorem classifyWalkForm_mixed31 {x b : T} {s y : S} {p : ℤ}
    (P : Table.Walk L s y) (c : (M.hom b (F.obj s)).X p) (U : Table.Walk M x b) :
    (classifyWalkForm31 F ((P.map (left F)).append
      (Table.Walk.cons (L:=glue F) (y:=Sum.inr b) (z:=Sum.inl s) (p:=p)
        (show ((glue F).hom (.inr b) (.inl s)).X p from c) (U.map (right F))))).val =
      WalkForm31.mixed (F:=F) (p:=p) P c U := by
  induction P with
  | nil =>
    exact congrArg (fun d : WalkForm31 F (.inr x) (.inr b) =>
      (WalkForm31.prepend31 F (p:=p)
        (show ((glue F).hom (.inr b) (.inl s)).X p from c) d).val)
      (classifyWalkForm_pureRight31 F U)
  | @cons y z q d P ih =>
    exact congrArg (fun v : WalkForm31 F (.inr x) (.inl y) =>
      (WalkForm31.prepend31 F (p:=q) ((left F).push y z q d) v).val) ih

#print axioms classifyWalkForm_pureLeft31
#print axioms classifyWalkForm_pureRight31
#print axioms classifyWalkForm_mixed31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
