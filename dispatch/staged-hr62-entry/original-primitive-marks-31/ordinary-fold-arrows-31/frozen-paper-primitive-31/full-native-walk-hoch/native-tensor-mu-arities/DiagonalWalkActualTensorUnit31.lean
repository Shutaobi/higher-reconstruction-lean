import HigherReconstruction.DiagonalWalkActualTensorHRestriction31
import HigherReconstruction.DiagonalWalkActualUnit31

/-! The unit in the actual full tensor presentation is exactly the
original array of identity arrows on empty inputs. A change of sign
or replacement of the marked unit would fail these readbacks. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower DiagonalClasses
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable {x y z : S} {p : ℤ}
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 151000

def nativeHochActualTensorUnitCycle31 (L : Table.{u,max u v,w} k S) :
    cycles (nativeHochActualTensorCochain31 L) 0 :=
  onCycles (nativeHochActualTensorChain31 L) 0 (actualWalkCycle31 (actualWalkUnitCycle31 L))

def nativeHochActualTensorUnit31 (L : Table.{u,max u v,w} k S) :
    H (nativeHochActualTensorCochain31 L) 0 :=
  cls (nativeHochActualTensorCochain31 L) 0 (nativeHochActualTensorUnitCycle31 L)

theorem nativeHochActualTensorUnit_nil31 (x : S) :
    (nativeHochActualTensorUnitCycle31 L).val x x (.nil x)
        (nativeHochPureTensor31 (.nil x) PUnit.unit)=L.id x :=
  (nativeHochActualTensorCycle_read31 (actualWalkUnitCycle31 L) (.nil x) PUnit.unit).trans rfl

theorem nativeHochActualTensorUnit_positive31 (s : NativeHochShape31 S x y)
    (u : nativeHochTuple31 L s) (a : (L.hom y z).X p) :
    (nativeHochActualTensorUnitCycle31 L).val x z (.cons p s)
        (nativeHochPureTensor31 (.cons p s) (a,u))=0 := by
  let t : NativeHochShape31 S x z := .cons p s
  let A : nativeHochTuple31 L t := (a,u)
  let w : Walk L x z := .cons a (nativeHochFill31 L s u)
  have hw : nativeHochFill31 L t A=w := rfl
  have e : w.deg+0=nativeHochDeg31 t+0 :=
    (congrArg (fun w : Walk L x z => w.deg+0) hw.symm).trans
      (congrArg (·+0) (nativeHochFill_deg31 t A))
  calc
    _ = (actualWalkUnitCycle31 L).terms (nativeHochFill31 L t A) (by rw [nativeHochFill_deg31]) :=
      nativeHochActualTensorCycle_read31 (actualWalkUnitCycle31 L) t A
    _ = (actualWalkUnitCycle31 L).terms w e := term_congr (actualWalkUnitCycle31 L).terms hw
    _ = 0 := constant_cons (actualWalkStrictId31 L) a (nativeHochFill31 L s u) e

theorem nativeHochActualTensorUnit_class31 (L : Table.{u,max u v,w} k S) :
    nativeHochActualTensorH31 L 0 (actualWalkUnit31 L)=nativeHochActualTensorUnit31 L :=
  nativeHochActualTensorH_class31 (actualWalkUnitCycle31 L)

theorem nativeHochActualTensorUnit_restrict31 (q : Total F) :
    onH (nativeHochActualTensorPull31 q) 0 (nativeHochActualTensorUnit31 M) =
      nativeHochActualTensorUnit31 L := by
  rw [← nativeHochActualTensorUnit_class31 M,← nativeHochActualTensorH_natural31 q,
    actualWalkUnit31_restrict F q,nativeHochActualTensorUnit_class31]

#print axioms nativeHochActualTensorUnit_nil31
#print axioms nativeHochActualTensorUnit_positive31
#print axioms nativeHochActualTensorUnit_class31
#print axioms nativeHochActualTensorUnit_restrict31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
