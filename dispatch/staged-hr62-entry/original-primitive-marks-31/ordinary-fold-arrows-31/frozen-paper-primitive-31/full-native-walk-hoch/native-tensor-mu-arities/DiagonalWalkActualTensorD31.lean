import HigherReconstruction.DiagonalWalkActualTensorDFaces31
import HigherReconstruction.DiagonalWalkNativeDifferentialComm31

/-! On every original pure tensor, the actual differential is minus
the actual signed brace commutator with the native structural cochain. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p n : ℤ}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 154000

theorem nativeHochActualTensorD_comm31 (f : multilinearTerms31 L (p+1))
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (h : nativeHochDeg31 s+((p+1)+1)=n) :
    h ▸ (((nativeHochActualTensorCochain31 L).d (p+1) (nativeHochActualTensorLinear31 L (p+1) f)) x y s
      (nativeHochPureTensor31 s a)) =
      -commutator (nativeStructure31 L) (rawCoeff31 f.val) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31];omega) :=
  (nativeHochActualTensorD_raw31 f s a h).trans
    (rawDiffNativeComm31 f.val f.property (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];exact h))

#print axioms nativeHochActualTensorD_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
