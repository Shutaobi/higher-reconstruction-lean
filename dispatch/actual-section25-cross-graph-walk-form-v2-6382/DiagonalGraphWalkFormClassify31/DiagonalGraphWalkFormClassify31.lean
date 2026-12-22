import HigherReconstruction.DiagonalGraphWalkForm31

/-! Every actual native walk has a normal form with its reading
equal to the original walk. This is a structural recursion on the
same finite walk, not a bound on its arity. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
variable (F : L.Embedding M)

def classifyWalkForm31 {x y : S ⊕ T} (W : Table.Walk (glue F) x y) :
    {d : WalkForm31 F x y // WalkForm31.read31 F d = W} :=
  Table.Walk.rec (motive:=fun y W => {d : WalkForm31 F x y // WalkForm31.read31 F d = W})
    (WalkForm31.nil31 F x)
    (fun {_ _ p} c _ ih =>
      let h := WalkForm31.prepend31 F (p:=p) c ih.val
      ⟨h.val, h.property.trans (congrArg (fun t => Table.Walk.cons (p:=p) c t) ih.property)⟩)
    W

theorem classifyWalkForm_read31 {x y : S ⊕ T} (W : Table.Walk (glue F) x y) :
    WalkForm31.read31 F (classifyWalkForm31 F W).val = W :=
  (classifyWalkForm31 F W).property

#print axioms classifyWalkForm31
#print axioms classifyWalkForm_read31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
