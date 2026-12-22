import HigherReconstruction.DiagonalMoritaTable
import Mathlib.Algebra.Module.ULift

/-!
A change of universe of the Hom carriers of a given lawful table.
Labels, homogeneous operations, and chosen degree-minus-one witnesses
are retained literally by ULift. This does not construct an actual
target table from a three-term window.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Cochain)

universe u v w
variable {k : Type u} [Field k]

def liftCochain (C : Cochain.{u,v} k) : Cochain.{u,v+1} k where
  X n := ULift.{v+1} (C.X n)
  d n :=
    { toFun := fun x => ULift.up (C.d n x.down)
      map_add' := fun x y => congrArg ULift.up (map_add (C.d n) x.down y.down)
      map_smul' := fun a x => congrArg ULift.up (map_smul (C.d n) a x.down) }
  dd n x := congrArg ULift.up (C.dd n x.down)

def componentEquiv (C : Cochain.{u,v} k) (n : ℤ) : C.X n ≃ₗ[k] (liftCochain C).X n where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compEquiv_d (C : Cochain.{u,v} k) (n : ℤ) (x : C.X n) :
    (liftCochain C).d n (componentEquiv C n x) =
      componentEquiv C (n+1) (C.d n x) := rfl

private theorem twist_up {M : Type v} [AddCommGroup M] (n : ℤ) (x : M) :
    DiagonalWeights.twist n (ULift.up x : ULift.{v+1} M) =
      ULift.up (DiagonalWeights.twist n x) := by
  by_cases h : n % 2 = 0
  · simp only [DiagonalWeights.twist,h,if_true]
  · simpa only [DiagonalWeights.twist,h,if_false] using
      (rfl : -(ULift.up x : ULift.{v+1} M) = ULift.up (-x))

variable {O : Type w} (T : Table.{u,v,w} k O)

private def liftMul {a b c : O} {p q n : ℤ} (e : p+q=n) :
    (liftCochain (T.hom b c)).X p →ₗ[k] (liftCochain (T.hom a b)).X q →ₗ[k]
      (liftCochain (T.hom a c)).X n := by
  refine LinearMap.mk₂ k (fun x y => ULift.up (T.m e x.down y.down)) ?_ ?_ ?_ ?_
  · intro x x' y
    exact congrArg (fun f : (T.hom a b).X q →ₗ[k] (T.hom a c).X n => ULift.up (f y.down))
      (map_add (T.m e) x.down x'.down)
  · intro s x y
    exact congrArg (fun f : (T.hom a b).X q →ₗ[k] (T.hom a c).X n => ULift.up (f y.down))
      (map_smul (T.m e) s x.down)
  · intro x y y'
    exact congrArg ULift.up (map_add (T.m e x.down) y.down y'.down)
  · intro s x y
    exact congrArg ULift.up (map_smul (T.m e x.down) s y.down)

/-- Same labels; no new morphisms, operations, or laws are assumed. -/
def liftTable : Table.{u,v+1,w} k O where
  hom a b := liftCochain (T.hom a b)
  id a := ULift.up (T.id a)
  m := liftMul T
  closed a := congrArg ULift.up (T.closed a)
  unit x := ⟨congrArg ULift.up (T.unit x.down).1, congrArg ULift.up (T.unit x.down).2⟩
  assoc e h x y z := congrArg ULift.up (T.assoc e h x.down y.down z.down)
  leibniz := by
    intro a b c p q n e x y
    change (ULift.up ((T.hom a c).d n (T.m e x.down y.down)) : ULift.{v+1} ((T.hom a c).X (n+1))) =
      ULift.up (T.m (show p+1+q=n+1 by omega) ((T.hom b c).d p x.down) y.down) +
        DiagonalWeights.twist p (ULift.up (T.m (show p+(q+1)=n+1 by omega) x.down ((T.hom a b).d q y.down)))
    rw [twist_up]
    exact congrArg ULift.up (T.leibniz e x.down y.down)

theorem liftTable_m_up {a b c : O} {p q n : ℤ} (e : p+q=n)
    (x : (T.hom b c).X p) (y : (T.hom a b).X q) :
    (liftTable T).m e (componentEquiv (T.hom b c) p x) (componentEquiv (T.hom a b) q y) =
      componentEquiv (T.hom a c) n (T.m e x y) := rfl

theorem liftTable_id_up (a : O) :
    (liftTable T).id a = componentEquiv (T.hom a a) 0 (T.id a) := rfl

theorem liftTable_contraction_iff (a : O) (h : (T.hom a a).X (-1)) :
    ((liftTable T).hom a a).d (-1) (componentEquiv (T.hom a a) (-1) h) = (liftTable T).id a ↔
      (T.hom a a).d (-1) h = T.id a :=
  ⟨fun e => congrArg ULift.down e, fun e => congrArg ULift.up e⟩

#print axioms liftCochain
#print axioms componentEquiv
#print axioms compEquiv_d
#print axioms liftTable
#print axioms liftTable_m_up
#print axioms liftTable_id_up
#print axioms liftTable_contraction_iff
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
