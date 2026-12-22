import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorRestriction31

/-! The normalized ordinary map has exactly the same app as the
original strict tensor restriction, including across object
universes. Cycles and coboundaries are taken in the normalized
convention, not in an independently supplied cohomology model. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower DiagonalEnriched
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable (q : Total F) {r : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 156000

def nativeOrdinaryLowenTensorPullCycles31 (r : ℤ) :
    cycles (nativeOrdinaryLowenTensorCochain31 M) r →ₗ[k] cycles (nativeOrdinaryLowenTensorCochain31 L) r :=
  (((nativeHochActualTensorPull31 q).app r).comp (cycles (nativeOrdinaryLowenTensorCochain31 M) r).subtype).codRestrict
    (cycles (nativeOrdinaryLowenTensorCochain31 L) r) (fun a => by
      change (nativeOrdinaryLowenTensorCochain31 L).d r ((nativeHochActualTensorPull31 q).app r a.val)=0
      rw [nativeOrdinaryLowenTensorPull_comm31,
        show (nativeOrdinaryLowenTensorCochain31 M).d r a.val=0 from a.property,map_zero])

theorem nativeOrdinaryLowenTensorPull_boundary31 (a : (nativeOrdinaryLowenTensorCochain31 M).X r)
    (ha : a ∈ boundaries (nativeOrdinaryLowenTensorCochain31 M) r) :
    (nativeHochActualTensorPull31 q).app r a ∈ boundaries (nativeOrdinaryLowenTensorCochain31 L) r := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, r=p+1 := ⟨r-1,by omega⟩
  obtain ⟨x,hx⟩ := (boundary_at (D:=nativeOrdinaryLowenTensorCochain31 M) (n:=p) a).mp ha
  exact (boundary_at (D:=nativeOrdinaryLowenTensorCochain31 L) (n:=p)
    ((nativeHochActualTensorPull31 q).app (p+1) a)).mpr
      ⟨(nativeHochActualTensorPull31 q).app p x,
        (nativeOrdinaryLowenTensorPull_comm31 q x).trans
          (congrArg ((nativeHochActualTensorPull31 q).app (p+1)) hx)⟩

def nativeOrdinaryLowenTensorPullH31 (r : ℤ) :
    H (nativeOrdinaryLowenTensorCochain31 M) r →ₗ[k] H (nativeOrdinaryLowenTensorCochain31 L) r :=
  (exacts (nativeOrdinaryLowenTensorCochain31 M) r).mapQ (exacts (nativeOrdinaryLowenTensorCochain31 L) r)
    (nativeOrdinaryLowenTensorPullCycles31 q r)
    (fun a ha => nativeOrdinaryLowenTensorPull_boundary31 q a.val ha)

theorem nativeOrdinaryLowenTensorPullH_cls31 (a : cycles (nativeOrdinaryLowenTensorCochain31 M) r) :
    nativeOrdinaryLowenTensorPullH31 q r (cls (nativeOrdinaryLowenTensorCochain31 M) r a) =
      cls (nativeOrdinaryLowenTensorCochain31 L) r (nativeOrdinaryLowenTensorPullCycles31 q r a) := rfl

#print axioms nativeOrdinaryLowenTensorPullCycles31
#print axioms nativeOrdinaryLowenTensorPull_boundary31
#print axioms nativeOrdinaryLowenTensorPullH_cls31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
