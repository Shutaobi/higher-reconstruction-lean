import HigherReconstruction.DiagonalEnhancementPull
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


def empty (k : Type u) [Field k] : Cochain.{u,v} k where
  X _ := PUnit
  d _ := 0
  dd _ _ := rfl

def edge : S ⊕ T → S ⊕ T → Cochain.{u,v} k
  | .inl x,.inl y => L.hom x y
  | .inl _,.inr _ => empty k
  | .inr x,.inl y => M.hom x (F.obj y)
  | .inr x,.inr y => M.hom x y

def identity : ∀ a, (edge F a a).X 0
  | .inl x => L.id x
  | .inr x => M.id x

def times {A B C : S ⊕ T} (e : i+j=n) :
    (edge F B C).X i →ₗ[k] (edge F A B).X j →ₗ[k] (edge F A C).X n :=
  match A,B,C with
  | inl x,inl y,inl z => L.m (a:=x) (b:=y) (c:=z) e
  | inr x,inl y,inl z => (M.m (a:=x) (b:=F.obj y) (c:=F.obj z) e).comp ((F.arrow.f y z).app i)
  | inr x,inr y,inl z => M.m (a:=x) (b:=y) (c:=F.obj z) e
  | inr x,inr y,inr z => M.m (a:=x) (b:=y) (c:=z) e
  | _,_,_ => 0

theorem closed (s : S ⊕ T) : (edge F s s).d 0 (identity F s) = 0 := by
  cases s with
  | inl x => exact L.closed x
  | inr x => exact M.closed x

theorem map_unit (s : S) : (F.arrow.f s s).app 0 (L.id s) = M.id (F.obj s) := F.arrow.one s

theorem unit {s t : S ⊕ T} (x : (edge F s t).X i) :
    times F (zero_add i) (identity F t) x = x ∧ times F (add_zero i) x (identity F s) = x := by
  cases s <;> cases t
  · exact L.unit x
  · exact ⟨rfl,rfl⟩
  · simp only [times,identity,edge,LinearMap.comp_apply]
    erw [map_unit]
    exact M.unit x
  · exact M.unit x

#print axioms times
#print axioms unit
end Graph
end Table
end HigherReconstruction.PointRecovery.Morita
end
