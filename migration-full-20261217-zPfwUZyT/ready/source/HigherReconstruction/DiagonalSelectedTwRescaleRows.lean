import HigherReconstruction.DiagonalSelectedTwRescaleMatrix
/-!
# The change on literal morphism complexes
Work with all entry-supported morphisms of every integer degree.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000

open Characteristic.Upper DiagonalTower
local notation "S₀" => literal (algebraMap k (P k I)) F
local notation "S₁" => literal (algebraMap k (P k J)) G
local notation "r₀" => Z2.raw (f:=F) (algebraMap k (P k I))
local notation "r₁" => Z2.raw (f:=G) (algebraMap k (P k J))
variable {q r w : Label F}

def image (q : Label F) : Label G := ⟨a.factor q.down⟩

theorem object_left (q : Label F) : a.back.image (a.image q) = q :=
  congrArg ULift.up (a.factor_left q.down)

theorem object_right (q : Label G) : a.image (a.back.image q) = q :=
  congrArg ULift.up (a.factor_right q.down)

def action (q r : Label F) (n : ℤ) :
    ((S₀).dg.hom q r).X n ≃ₗ[k] ((S₁).dg.hom (a.image q) (a.image r)).X n where
  toFun x := ⟨a.arr n x.val,a.arr_odd x.property⟩
  map_add' x y := Subtype.ext (map_add (a.arr n) x.val y.val)
  map_smul' c x := by
    apply Subtype.ext
    change a.arr n ((algebraMap k (P k I) c) • x.val) =
      (algebraMap k (P k J) c) • a.arr n x.val
    simpa only [IsScalarTower.algebraMap_smul] using (a.arr n).map_smul c x.val
  invFun y := ⟨a.back.arr n y.val,a.back.arr_odd y.property⟩
  left_inv x := Subtype.ext (a.arr_left n x.val)
  right_inv y := Subtype.ext (a.arr_right n y.val)

theorem action_entry {n : ℤ} (x : ((S₀).dg.hom q r).X n) :
    r₁ (a.action q r n x) = a.arr n (r₀ x) := rfl

/-- The inverse on entries is realized by the backward dg action,
not a choice of mere inverses on cohomology. The homogeneous basis
indices are literally unchanged, so no transport along equality of
factorizations obscures the two identities. -/
theorem backward_entries {n : ℤ} (x : ((S₀).dg.hom q r).X n) :
    r₀ (a.back.action (a.image q) (a.image r) n (a.action q r n x)) = r₀ x :=
  a.arr_left n (r₀ x)

theorem forward_entries {n : ℤ} {u v : Label G} (y : ((S₁).dg.hom u v).X n) :
    r₁ (a.action (a.back.image u) (a.back.image v) n (a.back.action u v n y)) = r₁ y :=
  a.arr_right n (r₁ y)

theorem action_comm {n : ℤ} (x : ((S₀).dg.hom q r).X n) :
    ((S₁).dg.hom (a.image q) (a.image r)).d n (a.action q r n x) =
      a.action q r (n+1) (((S₀).dg.hom q r).d n x) := by
  apply Subtype.ext
  change r₁ (((S₁).dg.hom (a.image q) (a.image r)).d n (a.action q r n x)) =
    r₁ (a.action q r (n+1) (((S₀).dg.hom q r).d n x))
  rw [Z2.entry_d,action_entry,action_entry,Z2.entry_d]
  exact (a.arr_d (n:=n) r.down.D q.down.D (r₀ x)).symm

def rows (q r : Label F) : Chain ((S₀).dg.hom q r) ((S₁).dg.hom (a.image q) (a.image r)) where
  app n := (a.action q r n).toLinearMap
  comm _ x := a.action_comm x

theorem action_one (q : Label F) :
    a.action q q 0 ((S₀).dg.id q) = (S₁).dg.id (a.image q) := by
  apply Subtype.ext
  change r₁ (a.action q q 0 ((S₀).dg.id q)) = r₁ ((S₁).dg.id (a.image q))
  rw [action_entry,Z2.entry_id,Z2.entry_id]
  exact a.arr_eye

theorem action_product {n m p : ℤ} (d : n+m=p)
    (x : ((S₀).dg.hom r w).X n) (y : ((S₀).dg.hom q r).X m) :
    a.action q w p ((S₀).dg.m d x y) = (S₁).dg.m d (a.action r w n x) (a.action q r m y) := by
  apply Subtype.ext
  change r₁ (a.action q w p ((S₀).dg.m d x y)) =
    r₁ ((S₁).dg.m d (a.action r w n x) (a.action q r m y))
  rw [action_entry,Z2.entry_mul,Z2.entry_mul,action_entry,action_entry]
  exact a.arr_mul d (r₀ x) (r₀ y)

#print axioms object_left
#print axioms object_right
#print axioms action
#print axioms backward_entries
#print axioms forward_entries
#print axioms action_comm
#print axioms rows
#print axioms action_one
#print axioms action_product
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
