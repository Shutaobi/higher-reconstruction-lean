import HigherReconstruction.DiagonalWalkActualTensorCochain31
import HigherReconstruction.DiagonalWalkNativeHochTensorPull31
import HigherReconstruction.DiagonalWalkNativeDifferentialComm31

/-! Coefficientwise signed bar differential on the full tensor
cochain complex. The output differential, all input faces, and both
outer faces are the original native ones on every pure tensor. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {p r n : ℤ}
set_option maxHeartbeats 1530000
set_option synthInstance.maxHeartbeats 159000

theorem nativeHochActualTensorD_raw31 (f : multilinearTerms31 L r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (e : nativeHochDeg31 s+(r+1)=n) :
    e ▸ ((nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)) x y s
      (nativeHochPureTensor31 s a) =
      rawCoeff31 (rawDiff31 L r f.val) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31];exact e) := by
  let w := nativeHochFill31 L s a
  have h₀ : w.deg+(r+1)=nativeHochDeg31 s+(r+1) :=
    congrArg (·+(r+1)) (nativeHochFill_deg31 s a)
  have hh : ((nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)) x y s
      (nativeHochPureTensor31 s a)=rawCoeff31 (rawDiff31 L r f.val) w h₀ :=
    (congrArg (fun Z : NativeHochTensorCochains31 L (r+1) => Z x y s (nativeHochPureTensor31 s a))
      (nativeHochActualTensor_comm31 r f)).trans (nativeHochActualTensor_read31 (r+1) (multilinearDiff31 L r f) s a)
  exact (congrArg (fun z => e ▸ z) hh).trans
    (nativeHochTermDegreeTransport31 (rawCoeff31 (rawDiff31 L r f.val)) w h₀ e)

theorem nativeHochActualTensorD_standard31 (f : multilinearTerms31 L r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (h : nativeHochDeg31 s+r=n) :
    (show nativeHochDeg31 s+(r+1)=n+1 from by omega) ▸
      (((nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)) x y s
        (nativeHochPureTensor31 s a)) =
      (L.hom x y).d n (rawCoeff31 f.val (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];exact h)) -
        rhs (rawCoeff31 f.val) (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];omega) :=
  (nativeHochActualTensorD_raw31 f s a (by omega)).trans
    (rawDiff31_read (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];exact h) f.val)

theorem nativeHochActualTensorD_comm31 (f : multilinearTerms31 L (p+1))
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (h : nativeHochDeg31 s+((p+1)+1)=n) :
    h ▸ (((nativeHochActualTensorCochain31 L).d (p+1) (nativeHochActualTensorLinear31 L (p+1) f)) x y s
      (nativeHochPureTensor31 s a)) =
      -commutator (nativeStructure31 L) (rawCoeff31 f.val) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31];omega) :=
  (nativeHochActualTensorD_raw31 f s a h).trans
    (rawDiffNativeComm31 f.val f.property (nativeHochFill31 L s a) (by rw [nativeHochFill_deg31];exact h))

#print axioms nativeHochActualTensorD_raw31
#print axioms nativeHochActualTensorD_standard31
#print axioms nativeHochActualTensorD_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
