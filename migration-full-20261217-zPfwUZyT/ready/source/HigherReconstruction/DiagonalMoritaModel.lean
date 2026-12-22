import HigherReconstruction.DiagonalMoritaTable
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} (φ : k →+* A)
open DiagonalTensor (forget)

def linearOp (e : i+j=n) :
    (forget φ (H V W)).X i →ₗ[k] (forget φ (H U V)).X j →ₗ[k] (forget φ (H U W)).X n where
  toFun x := {
    toFun := op e x
    map_add' := (op e x).map_add
    map_smul' a y := (op e x).map_smul (φ a) y }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change op e (x+y) z = op e x z + op e y z
    rw [map_add,LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun ((op e).map_smul (φ a) x) z

def model (V : S → Probe A p) : Table.{u,v,w} k S where
  hom i j := forget φ (H (V i) (V j))
  id i := idP (V i)
  m := linearOp φ
  closed i := idP_closed (V i)
  unit _ := ⟨rfl,rfl⟩
  assoc _ _ _ _ _ := rfl
  leibniz := op_d

def pair (U V : Probe A p) : Table.{u,v,0} k Bool :=
  model φ (fun t => if t then V else U)

theorem first (U V : Probe A p) : (pair φ U V).atLabel false = Endk φ U := rfl

theorem second (U V : Probe A p) : (pair φ U V).atLabel true = Endk φ V := rfl

#print axioms model
#print axioms first
#print axioms second
end HigherReconstruction.PointRecovery.Morita
end
