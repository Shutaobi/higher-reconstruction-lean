import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorCochain31
import HigherReconstruction.DiagonalWalkNativeHochArityGaugeRestrict31
import HigherReconstruction.DiagonalWalkActualTensorHRestrictCore31

/-! The normalized convention uses the identical actual strict
restriction map, not a new comparison associated to an equivalence.
The proof is across the two original object universes. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable {r : ℤ}
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 155000

theorem nativeHochActualTensorPull_transport31 (q : Total F) (f : multilinearTerms31 M r) :
    (nativeHochActualTensorPull31 q).app r (nativeHochActualTensorLinear31 M r f) =
      nativeHochActualTensorLinear31 L r (actualWalkPull31 q r f) := by
  let E := nativeHochActualTensorLinear31 M r
  change nativeHochActualTensorLinear31 L r (actualWalkPull31 q r (E.symm (E f))) =
    nativeHochActualTensorLinear31 L r (actualWalkPull31 q r f)
  rw [E.symm_apply_apply]

theorem nativeHochTensorArityGauge_restrict31 (q : Total F) (R : NativeHochTensorCochains31 M r) :
    nativeHochTensorArityGauge31 L r ((nativeHochActualTensorPull31 q).app r R) =
      (nativeHochActualTensorPull31 q).app r (nativeHochTensorArityGauge31 M r R) := by
  obtain ⟨f,rfl⟩ := (nativeHochActualTensorLinear31 M r).surjective R
  simp only [nativeHochActualTensorPull_transport31,nativeHochTensorArityGauge_actual31,
    nativeHochActualArityGauge_restrict31]

theorem nativeOrdinaryLowenTensorPull_comm31 (q : Total F) (R : NativeHochTensorCochains31 M r) :
    (nativeOrdinaryLowenTensorCochain31 L).d r ((nativeHochActualTensorPull31 q).app r R) =
      (nativeHochActualTensorPull31 q).app (r+1) ((nativeOrdinaryLowenTensorCochain31 M).d r R) := by
  let P := nativeHochActualTensorPull31 q
  let G := nativeHochTensorArityGauge31 M r
  let H := nativeHochTensorArityGauge31 L r
  let H' := nativeHochTensorArityGauge31 L (r+1)
  change H' ((nativeHochActualTensorCochain31 L).d r (H (P.app r R))) =
    P.app (r+1) (nativeHochTensorArityGauge31 M (r+1) ((nativeHochActualTensorCochain31 M).d r (G R)))
  calc
    _ = H' ((nativeHochActualTensorCochain31 L).d r (P.app r (G R))) :=
      congrArg (fun Z => H' ((nativeHochActualTensorCochain31 L).d r Z))
        (nativeHochTensorArityGauge_restrict31 q R)
    _ = H' (P.app (r+1) ((nativeHochActualTensorCochain31 M).d r (G R))) :=
      congrArg H' (P.comm r (G R))
    _ = _ := nativeHochTensorArityGauge_restrict31 q ((nativeHochActualTensorCochain31 M).d r (G R))

#print axioms nativeHochActualTensorPull_transport31
#print axioms nativeHochTensorArityGauge_restrict31
#print axioms nativeOrdinaryLowenTensorPull_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
