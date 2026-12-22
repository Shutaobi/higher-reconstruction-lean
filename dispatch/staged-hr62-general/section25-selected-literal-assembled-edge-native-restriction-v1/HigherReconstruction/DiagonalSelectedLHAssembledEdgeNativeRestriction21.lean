import HigherReconstruction.DiagonalSelectedLHCOSIndexedSource21
import HigherReconstruction.DiagonalSelectedLHAssembledEdgeRead21
import HigherReconstruction.DiagonalDGAChange

/-! Restrict the literal Hom(x,z) right module along the degree read
of the same assembled edge. This is ordinary dg restriction; no
projectivity, compactness, or replacement of the original f is involved. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalDGA DiagonalRight HHPrimitive
universe u v

variable {k : Type u} [Field k] {S : Type v} (L : Table.{u,u,v} k S) (x : S)

def actualEndRepresentable21 (z : S) : ModuleR (L.atLabel x).source where
  c _ := L.hom x z
  act {_X _Y} n q t e := (L.m (a := x) (b := x) (c := z) e).flip
  unital _ _ a := (L.unit a).2
  assoc _ _ _ a b c := L.assoc rfl rfl a b c
  leibniz _ _ a b := L.leibniz rfl a b

variable {A : COS.AlgebraDG k} (f : COS.Edge A (dg (L.atLabel x)))

def assembledEdgeMorphism21 :
    DiagonalDGA.Morphism (RingHom.id k) (COS.indexedAlgebra21 A) (L.atLabel x) where
  f := {
    app i := {
      toFun := assembledEdgeAt21 L x f i
      map_add' := map_add _
      map_smul' r a := by
        change assembledEdgeAt21 L x f i (r • a) = r • assembledEdgeAt21 L x f i a
        exact map_smul (assembledEdgeAt21 L x f i) r a }
    comm i a := (assembledEdgeAt_chain21 L x f i a).symm }
  one := assembledEdgeAt_one21 L x f
  mul e a b := assembledEdgeAt_mul21 L x f e a b

def assembledRestrictedRepresentable21 (z : S) :
    ModuleR (COS.indexedAlgebra21 A).source :=
  (assembledEdgeMorphism21 L x f).res (actualEndRepresentable21 L x z)

theorem assembledRestrictedRepresentable_action21 (z : S) {i q n : ℤ} (e : i+q=n)
    (a : A.W q) (m : (L.hom x z).X i) :
    (assembledRestrictedRepresentable21 L x f z).act (X := ()) (Y := ())
        i q n e a m =
      L.m e m (assembledEdgeAt21 L x f q a) := rfl

#print axioms actualEndRepresentable21
#print axioms assembledEdgeMorphism21
#print axioms assembledRestrictedRepresentable21
#print axioms assembledRestrictedRepresentable_action21
end HigherReconstruction.PointRecovery.Morita.Assemble
end
