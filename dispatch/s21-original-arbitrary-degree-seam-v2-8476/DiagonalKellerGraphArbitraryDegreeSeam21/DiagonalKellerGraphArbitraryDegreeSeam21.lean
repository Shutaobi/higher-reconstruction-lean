import HigherReconstruction.DiagonalKellerWalkArbitraryDegreeRhs21
import HigherReconstruction.DiagonalWalkCycle
import HigherReconstruction.DiagonalGraphTable
import Mathlib.Tactic.Abel

/-! A single closed mixed identity in the literal forward graph.
A given arbitrary-degree graph cocycle supplies the exact native
unary primitive between its two head evaluations at that object.
This does not assert a bimodule or derived natural transformation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}

namespace Walk
variable {x y : S} {m : ℤ}

private theorem twist_neg_index21 {V : Type*} [AddCommGroup V] (j : ℤ) (z : V) :
    twist (-j) z = twist j z := by
  unfold twist
  split <;> split <;> first | omega | rfl

def ordinaryWalkClosedZeroPrimitive21 (c : Walk.Cycle L (m+1)) (a : L.ZMap x y 0) :
    (L.hom x y).X m :=
  -twist (m+1) (c.terms (cons a.val (.nil x)) (n:=m) (by rw [deg_cons,deg_nil]; omega))

theorem ordinaryWalkClosedZeroPrimitive_d21 (c : Walk.Cycle L (m+1)) (a : L.ZMap x y 0) :
    (L.hom x y).d m (ordinaryWalkClosedZeroPrimitive21 c a) =
      L.m (add_zero (m+1)) (ordinaryWalkHeadAtDegree21 c.terms y) a.val -
        L.m (zero_add (m+1)) a.val (ordinaryWalkHeadAtDegree21 c.terms x) := by
  have ha : c.terms (cons ((L.hom x y).d 0 a.val) (.nil x)) (n:=m+1)
      (by rw [deg_cons,deg_nil]; omega) = 0 := by
    obtain ⟨e,he⟩ := c.linear (p:=1) (n:=m+1) (.nil y) (.nil x)
      (by rw [deg_nil,deg_nil]; omega)
    calc
      _ = e ((L.hom x y).d 0 a.val) := he _
      _ = 0 := by rw [a.property,map_zero]
  have he := (c.cycle (n:=m) (cons a.val (.nil x))
    (by rw [deg_cons,deg_nil]; omega)).trans
      (ordinaryWalk_rhs_one_atDegree21 c.terms a.val (n:=m+1) (by omega))
  have hsign : (m+1)*(0-1) = -(m+1) := by simp only [zero_sub,mul_neg,mul_one]
  have hz : twist (m+1) (0 : (L.hom x y).X (m+1)) = 0 := by
    unfold twist
    split <;> simp
  rw [ha,hz,neg_zero] at he
  rw [zero_add (-twist (m+1)
      (L.m (add_zero (m+1)) (ordinaryWalkHeadAtDegree21 c.terms y) a.val)),
    hsign,twist_neg_index21] at he
  rw [ordinaryWalkClosedZeroPrimitive21,map_neg,twist_map,he]
  by_cases hp : (m+1) % 2 = 0
  · simp only [twist,if_pos hp]
    abel
  · simp only [twist,if_neg hp]
    abel

#print axioms ordinaryWalkClosedZeroPrimitive_d21
end Walk

namespace Graph
open Table.Walk
variable (F : L.Embedding M) {m : ℤ}

def ordinaryGraphSeamPrimitive21 (c : Walk.Cycle (glue F) (m+1)) (a : S) :
    (M.hom (F.obj a) (F.obj a)).X m :=
  show ((glue F).hom (Sum.inr (F.obj a)) (Sum.inl a)).X m from
    ordinaryWalkClosedZeroPrimitive21 (L:=glue F) c (seam F a)

theorem ordinaryGraphSeamPrimitive_d21 (c : Walk.Cycle (glue F) (m+1)) (a : S) :
    (M.hom (F.obj a) (F.obj a)).d m (ordinaryGraphSeamPrimitive21 F c a) =
      F.push a a (m+1) (ordinaryWalkHeadAtDegree21 c.terms (Sum.inl a)) -
        (show (M.hom (F.obj a) (F.obj a)).X (m+1) from
          ordinaryWalkHeadAtDegree21 (L:=glue F) c.terms (Sum.inr (F.obj a))) := by
  let A : (L.hom a a).X (m+1) :=
    ordinaryWalkHeadAtDegree21 (L:=glue F) c.terms (Sum.inl a)
  let B : (M.hom (F.obj a) (F.obj a)).X (m+1) :=
    ordinaryWalkHeadAtDegree21 (L:=glue F) c.terms (Sum.inr (F.obj a))
  have e := ordinaryWalkClosedZeroPrimitive_d21 (L:=glue F) c (seam F a)
  change
    (M.hom (F.obj a) (F.obj a)).d m (ordinaryGraphSeamPrimitive21 F c a) =
      M.m (add_zero (m+1)) (F.push a a (m+1) A) (M.id (F.obj a)) -
      M.m (zero_add (m+1)) (M.id (F.obj a)) B at e
  exact e.trans
    (congrArg₂ (fun x y : (M.hom (F.obj a) (F.obj a)).X (m+1) => x-y)
      (M.unit (F.push a a (m+1) A)).2 (M.unit B).1)

#print axioms ordinaryGraphSeamPrimitive21
#print axioms ordinaryGraphSeamPrimitive_d21
end Graph
end HigherReconstruction.PointRecovery.Morita.Table
end
