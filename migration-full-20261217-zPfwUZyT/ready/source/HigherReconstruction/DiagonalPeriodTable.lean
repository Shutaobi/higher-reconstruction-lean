import HigherReconstruction.HHPeriodRoute
import HigherReconstruction.DiagonalEnhancementRestrict
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
open HigherReconstruction.PointRecovery.Morita
open DiagonalTower DiagonalWeights DiagonalEnriched
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
    {X Y Z : O} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000


namespace Chains
variable (A : Chains k O)

def levels (X Y : O) : Cochain k where
  X i := A.raw.space k X Y i
  d i := (A.d X Y).restrict (by
    intro a h
    exact A.shift (show a ∈ A.raw.W X Y i from h))
  dd _ x := Subtype.ext (A.zero x.val)

def composition (e : i+j=n) :
    (A.levels Y Z).X i →ₗ[k] (A.levels X Y).X j →ₗ[k] (A.levels X Z).X n where
  toFun x := {
    toFun y := ⟨A.raw.mul y.val x.val,A.raw.mul_mem' y.property x.property ((add_comm j i).trans e)⟩
    map_add' y z := Subtype.ext (A.raw.add_mul y.val z.val x.val)
    map_smul' r y := Subtype.ext (Enriched.smul_left r y.val x.val) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (A.raw.mul_add z.val x.val y.val)
  map_smul' r x := LinearMap.ext fun z => Subtype.ext (Enriched.smul_right r z.val x.val)

def table : Table.{u,u,v} k O where
  hom := A.levels
  id X := ⟨_,A.raw.one_mem X⟩
  m := A.composition
  closed X := Subtype.ext (A.unit X)
  unit x := ⟨Subtype.ext (A.raw.mul_one x.val), Subtype.ext (A.raw.one_mul x.val)⟩
  assoc _ _ x y z := Subtype.ext (A.raw.assoc z.val y.val x.val).symm
  leibniz {X Y Z i j n} e x y := by
    apply Subtype.ext
    have h := A.leibniz y.val x.val (show x.val ∈ A.raw.W Y Z i from x.property)
    unfold koszulSign at h
    unfold twist
    split
    · rename_i g
      rw [if_pos g,one_smul] at h
      exact h
    · rename_i g
      rw [if_neg g,neg_one_smul] at h
      exact h
#print axioms table
end Chains

def World.enhancement (A : World.{u,v} k) : Category.{u,u,v} k :=
  ⟨A.O,A.B.chain.table⟩
#print axioms World.enhancement
end HigherReconstruction.Periodic.Cat
end
