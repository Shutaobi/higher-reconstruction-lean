import HigherReconstruction.DiagonalGraphBridge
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


namespace Graph
open Sum
variable {N : Table.{u,v,b} k J} {O : Table.{u,v,c} k K}
    {F : L.Embedding M} {G : N.Embedding O} {A : L.Embedding N} {B : M.Embedding O}
    (h : (F.combine B).Iso (A.combine G))


def edgeMap : ∀ x y, Chain (edge F x y) (edge G (Sum.map A.obj B.obj x) (Sum.map A.obj B.obj y))
  | inl x,inl y => A.arrow.f x y
  | inr x,inr y => B.arrow.f x y
  | inr t,inl s => bridge h t s
  | inl _,inr _ => Chain.id (empty k)

theorem edge_unit (x : S ⊕ T) :
    (edgeMap h x x).app 0 (identity F x) = identity G (Sum.map A.obj B.obj x) := by
  cases x
  · exact map_unit A _
  · exact map_unit B _

theorem edge_mul {a b c : S ⊕ T} (e : i+j=n)
    (x : (edge F b c).X i) (y : (edge F a b).X j) :
    (edgeMap h a c).app n (times F e x y) = times G e
      ((edgeMap h b c).app i x) ((edgeMap h a b).app j y) := by
  cases a <;> cases b <;> cases c
  all_goals first
    | exact map_mul A e x y
    | exact map_mul B e x y
    | exact bridge_left h e x y
    | exact bridge_right h e x y
    | (have hx := void_zero F x; rw [hx]; simp only [map_zero,LinearMap.zero_apply])
    | (have hy := void_zero F y; rw [hy]; simp only [map_zero])

theorem edge_bij (qA : ∀ x y n, Function.Bijective (A.push x y n))
    (qB : ∀ x y n, Function.Bijective (B.push x y n))
    (x y : S ⊕ T) (n : ℤ) : Function.Bijective ((edgeMap h x y).app n) := by
  cases x <;> cases y
  · exact qA _ _ _
  · exact Function.bijective_id
  · exact bridge_bij h qB _ _ _
  · exact qB _ _ _

theorem edge_cover (qA : ∀ x y n, Function.Bijective (A.push x y n))
    (qB : ∀ x y n, Function.Bijective (B.push x y n))
    (x y : S ⊕ T) : Cover (edgeMap h x y) where
  onto n := (edge_bij h qA qB x y n).surjective
  acyclic n z _ hz := by
    have ez : z = 0 := (edge_bij h qA qB x y _).injective (hz.trans (map_zero _).symm)
    exact ⟨0,by rw [ez,map_zero],map_zero _⟩

def compare (qA : ∀ x y n, Function.Bijective (A.push x y n))
    (qB : ∀ x y n, Function.Bijective (B.push x y n)) :
    (glue F).Embedding (glue G) where
  obj := Sum.map A.obj B.obj
  arrow := {
    f := edgeMap h
    one := edge_unit h
    mul := edge_mul h
    quasi x y := (edge_cover h qA qB x y).quasi }

#print axioms edge_mul
#print axioms edge_bij
#print axioms compare
end Graph
end Table
end HigherReconstruction.PointRecovery.Morita
end
