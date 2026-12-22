import HigherReconstruction.DiagonalWalkActualTensorCochain31
import HigherReconstruction.DiagonalWalkActualClasses31

/-! The native full tensor presentation gives the actual cohomology
of the same native Hochschild complex, with the chosen original
closed coefficients read literally. This uses no graph equivalence. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {r : ℤ}
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 153000

def nativeHochActualTensorChain31 (L : Table.{u,max u v,w} k S) :
    Chain (actualWalkHochschild31 L) (nativeHochActualTensorCochain31 L) where
  app r := (nativeHochActualTensorLinear31 L r).toLinearMap
  comm r f := nativeHochActualTensor_comm31 r f

theorem nativeHochActualTensorChain_quasi31 (L : Table.{u,max u v,w} k S) :
    Quasi (nativeHochActualTensorChain31 L) := by
  constructor
  · intro i y hy
    let E := nativeHochActualTensorLinear31 L (i+1)
    let F := nativeHochActualTensorLinear31 L ((i+1)+1)
    let a := E.symm y
    have ha : (actualWalkHochschild31 L).d (i+1) a=0 := by
      apply F.injective
      calc
        _ = (nativeHochActualTensorCochain31 L).d (i+1) (E a) :=
          (nativeHochActualTensor_comm31 (i+1) a).symm
        _ = 0 := (congrArg ((nativeHochActualTensorCochain31 L).d (i+1)) (E.apply_symm_apply y)).trans hy
        _ = _ := (map_zero F).symm
    refine ⟨a,ha,0,?_⟩
    change E a+(nativeHochActualTensorCochain31 L).d i 0=y
    rw [map_zero,add_zero]
    exact E.apply_symm_apply y
  · intro i x _ hx
    obtain ⟨y,hy⟩ := hx
    let E := nativeHochActualTensorLinear31 L i
    let F := nativeHochActualTensorLinear31 L (i+1)
    let a := E.symm y
    refine ⟨a,?_⟩
    apply F.injective
    calc
      _ = (nativeHochActualTensorCochain31 L).d i (E a) := (nativeHochActualTensor_comm31 i a).symm
      _ = (nativeHochActualTensorCochain31 L).d i y :=
        congrArg ((nativeHochActualTensorCochain31 L).d i) (E.apply_symm_apply y)
      _ = _ := hy

def nativeHochActualTensorH31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    H (actualWalkHochschild31 L) r ≃ₗ[k] H (nativeHochActualTensorCochain31 L) r :=
  LinearEquiv.ofBijective (onH (nativeHochActualTensorChain31 L) r)
    (onH_bij _ (nativeHochActualTensorChain_quasi31 L) r)

theorem nativeHochActualTensorH_class31 (c : Cycle L r) :
    nativeHochActualTensorH31 L r (actualWalkClass31 c) =
      cls (nativeHochActualTensorCochain31 L) r (onCycles (nativeHochActualTensorChain31 L) r (actualWalkCycle31 c)) :=
  onH_cls (nativeHochActualTensorChain31 L) (actualWalkCycle31 c)

theorem nativeHochActualTensorCycle_read31 (c : Cycle L r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s) :
    (onCycles (nativeHochActualTensorChain31 L) r (actualWalkCycle31 c)).val
      x y s (nativeHochPureTensor31 s a) =
      c.terms (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31]) :=
  (nativeHochActualTensor_read31 r (actualWalkCycle31 c).val s a).trans
    (actualWalkTerm31_eval c.terms c.linear (nativeHochFill31 L s a) _)

#print axioms nativeHochActualTensorChain_quasi31
#print axioms nativeHochActualTensorH_class31
#print axioms nativeHochActualTensorCycle_read31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
