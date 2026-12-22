import HigherReconstruction.DiagonalWalkActualTensorCochain31

/-! Literal tensor transport of the original output and input-face
differential, at all arities. This arithmetic layer does not presume
Lowen's bracket comparison or run through restriction to a full subcategory. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {r n : ℤ}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 153000

theorem nativeHochActualTensorD_raw31 (f : multilinearTerms31 L r)
    (s : NativeHochShape31 S x y) (a : nativeHochTuple31 L s)
    (e : nativeHochDeg31 s+(r+1)=n) :
    e ▸ ((nativeHochActualTensorCochain31 L).d r (nativeHochActualTensorLinear31 L r f)) x y s
      (nativeHochPureTensor31 s a) =
      rawCoeff31 (rawDiff31 L r f.val) (nativeHochFill31 L s a)
        (by rw [nativeHochFill_deg31];exact e) := by
  subst n
  exact (congrArg (fun Z : NativeHochTensorCochains31 L (r+1) => Z x y s (nativeHochPureTensor31 s a))
      (nativeHochActualTensor_comm31 r f)).trans
    (nativeHochActualTensor_read31 (r+1) (multilinearDiff31 L r f) s a)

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

#print axioms nativeHochActualTensorD_raw31
#print axioms nativeHochActualTensorD_standard31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
