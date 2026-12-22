import HigherReconstruction.DiagonalWalkActualTensorCochain31

/-! Reading an original all-degree Walk from the actual tensor
presentation, with one explicit degree transport. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {r n : ℤ} {x y : S}
set_option maxHeartbeats 1440000
set_option synthInstance.maxHeartbeats 152000

theorem nativeHochActualTensor_valueOfWalk31 (f : multilinearTerms31 L r)
    (w : Walk L x y) (h : w.deg+r=n) :
    rawCoeff31 f.val w h =
      ((congrArg (·+r) (nativeHochShapeOf_deg31 w)).trans h) ▸
        nativeHochActualTensorLinear31 L r f x y (nativeHochShapeOf31 w)
          (nativeHochPureTensor31 (nativeHochShapeOf31 w) (nativeHochValues31 w)) := by
  let g : {f : TermsAt L r // Multilinear f} := ⟨rawCoeff31 f.val,f.property⟩
  let E := nativeHochTensorEquiv31 L r
  have hE : nativeHochTerms_ofTensor31 (E g)=g.val :=
    congrArg Subtype.val (E.left_inv g)
  exact (congrArg (fun q : TermsAt L r => q w h) hE).symm

#print axioms nativeHochActualTensor_valueOfWalk31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
