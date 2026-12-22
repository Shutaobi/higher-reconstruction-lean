import HigherReconstruction.DiagonalWalkActualTensorH31
import HigherReconstruction.DiagonalWalkActualHRestriction31

/-! Transport exactly the established strict original cochain map
through the actual tensor cochain isomorphisms. The ordinary pure-map
readback is a separate check, not an alternate definition. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower DiagonalEnriched
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable (q : Total F) {r : ℤ}
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 156000

/-- The original two object universes may be different. The fields are
the usual chain-map fields, without forcing their carriers into one
universe or changing the source/target complexes. -/
structure ActualTensorAcrossChain31
    (L : Table.{u,max u v,w} k S) (M : Table.{u,max u v,t} k T) where
  app : ∀ r : ℤ, (nativeHochActualTensorCochain31 M).X r →ₗ[k]
    (nativeHochActualTensorCochain31 L).X r
  comm : ∀ (r : ℤ) (f : (nativeHochActualTensorCochain31 M).X r),
    (nativeHochActualTensorCochain31 L).d r (app r f) =
      app (r+1) ((nativeHochActualTensorCochain31 M).d r f)

def nativeHochActualTensorPull31 : ActualTensorAcrossChain31 L M where
  app r := (nativeHochActualTensorLinear31 L r).toLinearMap.comp
    ((actualWalkPull31 q r).comp (nativeHochActualTensorLinear31 M r).symm.toLinearMap)
  comm r f := by
    let E := nativeHochActualTensorLinear31 M r
    let E' := nativeHochActualTensorLinear31 M (r+1)
    let I := nativeHochActualTensorLinear31 L r
    let I' := nativeHochActualTensorLinear31 L (r+1)
    let a := E.symm f
    have h₀ : E a=f := E.apply_symm_apply f
    have h₁ : E'.symm ((nativeHochActualTensorCochain31 M).d r f)=(actualWalkHochschild31 M).d r a := by
      apply E'.injective
      calc
        _ = (nativeHochActualTensorCochain31 M).d r f := E'.apply_symm_apply _
        _ = (nativeHochActualTensorCochain31 M).d r (E a) :=
          congrArg ((nativeHochActualTensorCochain31 M).d r) h₀.symm
        _ = _ := nativeHochActualTensor_comm31 r a
    change (nativeHochActualTensorCochain31 L).d r (I (actualWalkPull31 q r a)) =
      I' (actualWalkPull31 q (r+1) (E'.symm ((nativeHochActualTensorCochain31 M).d r f)))
    exact (nativeHochActualTensor_comm31 r (actualWalkPull31 q r a)).trans
      (congrArg I' ((actualWalkPull31_comm q r a).trans
        (congrArg (actualWalkPull31 q (r+1)) h₁.symm)))

def nativeHochActualTensorPullCycles31 (r : ℤ) :
    cycles (nativeHochActualTensorCochain31 M) r →ₗ[k] cycles (nativeHochActualTensorCochain31 L) r :=
  (((nativeHochActualTensorPull31 q).app r).comp (cycles (nativeHochActualTensorCochain31 M) r).subtype).codRestrict
    (cycles (nativeHochActualTensorCochain31 L) r) (fun a => by
      change (nativeHochActualTensorCochain31 L).d r ((nativeHochActualTensorPull31 q).app r a.val)=0
      rw [(nativeHochActualTensorPull31 q).comm,
        show (nativeHochActualTensorCochain31 M).d r a.val=0 from a.property,map_zero])

theorem nativeHochActualTensorPull_boundary31 {r : ℤ} (a : (nativeHochActualTensorCochain31 M).X r)
    (ha : a ∈ boundaries (nativeHochActualTensorCochain31 M) r) :
    (nativeHochActualTensorPull31 q).app r a ∈ boundaries (nativeHochActualTensorCochain31 L) r := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, r=p+1 := ⟨r-1,by omega⟩
  obtain ⟨x,hx⟩ := (boundary_at (D:=nativeHochActualTensorCochain31 M) (n:=p) a).mp ha
  exact (boundary_at (D:=nativeHochActualTensorCochain31 L) (n:=p)
    ((nativeHochActualTensorPull31 q).app (p+1) a)).mpr
      ⟨(nativeHochActualTensorPull31 q).app p x,
        ((nativeHochActualTensorPull31 q).comm p x).trans
          (congrArg ((nativeHochActualTensorPull31 q).app (p+1)) hx)⟩

def nativeHochActualTensorPullH31 (r : ℤ) :
    H (nativeHochActualTensorCochain31 M) r →ₗ[k] H (nativeHochActualTensorCochain31 L) r :=
  (exacts (nativeHochActualTensorCochain31 M) r).mapQ (exacts (nativeHochActualTensorCochain31 L) r)
    (nativeHochActualTensorPullCycles31 q r)
    (fun a ha => nativeHochActualTensorPull_boundary31 q a.val ha)

theorem nativeHochActualTensorPullH_cls31 (a : cycles (nativeHochActualTensorCochain31 M) r) :
    nativeHochActualTensorPullH31 q r (cls (nativeHochActualTensorCochain31 M) r a) =
      cls (nativeHochActualTensorCochain31 L) r (nativeHochActualTensorPullCycles31 q r a) := rfl

theorem nativeHochActualTensorH_natural31 (a : H (actualWalkHochschild31 M) r) :
    nativeHochActualTensorH31 L r (actualWalkPullH31 q r a) =
      nativeHochActualTensorPullH31 q r (nativeHochActualTensorH31 M r a) := by
  obtain ⟨c,rfl⟩ := actualWalkClass31_surjective a
  rw [actualWalkPullH31_literal,nativeHochActualTensorH_class31,nativeHochActualTensorH_class31,nativeHochActualTensorPullH_cls31]
  apply congrArg (cls (nativeHochActualTensorCochain31 L) r)
  apply Subtype.ext
  let E := nativeHochActualTensorLinear31 M r
  let I := nativeHochActualTensorLinear31 L r
  change I (actualWalkCycle31 (Cycle.restrict q c)).val=
    I (actualWalkPull31 q r (E.symm (E (actualWalkCycle31 c).val)))
  rw [E.symm_apply_apply]
  exact congrArg I ((congrArg Subtype.val (actualWalkPullCycles31_literal q c)).symm)

#print axioms nativeHochActualTensorPull31
#print axioms nativeHochActualTensorPullCycles31
#print axioms nativeHochActualTensorPull_boundary31
#print axioms nativeHochActualTensorPullH31
#print axioms nativeHochActualTensorPullH_cls31
#print axioms nativeHochActualTensorH_natural31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
