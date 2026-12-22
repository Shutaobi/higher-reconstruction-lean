import HigherReconstruction.DiagonalGraphLaw
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/- Keller, §4.5. Objects on the left belong to A, objects on the
right to B. For F : A → B the only off-diagonal arrows are b ⟶ a
with entries B(b, F a); no inversion or opposite-category ambiguity. -/
namespace Graph
open Sum
variable (F : L.Embedding M)


/-- Keller's upper triangular category on the graph of a dg functor. -/
def glue : Table.{u,v,max w a} k (S ⊕ T) where
  hom := edge F
  id := identity F
  m := times F
  closed := closed F
  unit := unit F
  assoc := assoc F
  leibniz := differential F

theorem left_def : (glue F).full Sum.inl = L := rfl
theorem right_def : (glue F).full Sum.inr = M := rfl

def left : L.Embedding (glue F) := ⟨Sum.inl,L.identity⟩
def right : M.Embedding (glue F) := ⟨Sum.inr,M.identity⟩

def seam (x : S) : (glue F).ZMap (.inr (F.obj x)) (.inl x) 0 :=
  ⟨M.id (F.obj x),M.closed (F.obj x)⟩

#print axioms glue
#print axioms seam
end Graph
end Table
end HigherReconstruction.PointRecovery.Morita
end
