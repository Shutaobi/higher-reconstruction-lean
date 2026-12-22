import HigherReconstruction.DiagonalStrictProduct
import HigherReconstruction.DiagonalClassProduct

/-!
# The original End(Δ) operator product descends on the source

Both well-definedness arguments are independent of the derived-category
inputs. The boundary on the right needs the actual parity in Δ.
-/
namespace HigherReconstruction.DiagonalComparison
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalEnd DiagonalCurved DiagonalRight DiagonalResidue DiagonalMixed
open DiagonalDualProbe DiagonalEnriched DiagonalTower DiagonalHom
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
open DiagonalClasses DiagonalWeights CompletedDiagonalOperators
variable {n m t : ℤ}

theorem by_operator (z : (endComplex F).X n) (w : (endComplex F).X t)
    (e : t+1=n) (h : ((endComplex F).d t w).val = z.val) :
    z ∈ boundaries (endComplex F) n := by
  subst n
  exact (boundary_at _).mpr ⟨w,Subtype.ext h⟩

theorem boundary_left {x : (endComplex F).X n} {y : (endComplex F).X m}
    (hx : x ∈ boundaries (endComplex F) n) (hy : (endComplex F).d m y = 0) :
    compose x y ∈ boundaries (endComplex F) (n+m) := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, n=l+1 := ⟨n-1,by omega⟩
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hx
  apply by_operator _ (compose z y) (by omega)
  change differential F m y = 0 at hy
  rw [show ((endComplex F).d (l+m) (compose z y)).val = _ from compose_delta F z y,hy]
  change _ + _ * 0 = _
  rw [mul_zero,add_zero]
  rfl

theorem boundary_right {x : (endComplex F).X n} {y : (endComplex F).X m}
    (hx : (endComplex F).d n x = 0) (hy : y ∈ boundaries (endComplex F) m) :
    compose x y ∈ boundaries (endComplex F) (n+m) := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ, m=l+1 := ⟨m-1,by omega⟩
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hy
  apply by_operator _ (twist n (compose x z)) (by omega)
  change differential F n x = 0 at hx
  rw [twist_map]
  have h : ((endComplex F).d (n+l) (compose x z)).val =
      twist n x.val * (differential F l z).val := by
    rw [show ((endComplex F).d (n+l) (compose x z)).val = _ from compose_delta F x z,
      hx,parity_twist n x.val x.property]
    exact (zero_add _).trans rfl
  unfold twist at *
  split at h
  · rename_i he
    rw [if_pos he]
    exact h
  · rename_i he
    rw [if_neg he,Submodule.coe_neg,h]
    exact (congrArg Neg.neg (_root_.neg_mul x.val (differential F l z).val)).trans (neg_neg _)

def endCycle (x : cycles (endComplex F) n) (y : cycles (endComplex F) m) :
    cycles (endComplex F) (n+m) :=
  ⟨compose x.val y.val,compose_closed x.val y.val x.property y.property⟩

def endMult (x : H (endComplex F) n) (y : H (endComplex F) m) : H (endComplex F) (n+m) :=
  cls (endComplex F) (n+m) (endCycle (pick _ _ x) (pick _ _ y))

theorem endMult_cls (x : cycles (endComplex F) n) (y : cycles (endComplex F) m) :
    endMult (cls (endComplex F) n x) (cls (endComplex F) m y) =
      cls (endComplex F) (n+m) (endCycle x y) := by
  apply congr_two endCycle _ _ (cls_pick (cls (endComplex F) n x)) (cls_pick (cls (endComplex F) m y))
  · intro a a' b ha
    have hc : (endCycle a b).val - (endCycle a' b).val = compose (k:=k) (I:=I) (n:=n) (m:=m) (a.val-a'.val) b.val :=
      Subtype.ext (sub_mul a.val.val a'.val.val b.val.val).symm
    rw [hc]
    exact boundary_left ha b.property
  · intro a b b' hb
    have hc : (endCycle a b).val - (endCycle a b').val = compose (k:=k) (I:=I) (n:=n) (m:=m) a.val (b.val-b'.val) :=
      Subtype.ext (mul_sub a.val.val b.val.val b'.val.val).symm
    rw [hc]
    exact boundary_right a.property hb

#print axioms boundary_left
#print axioms boundary_right
#print axioms endMult_cls
end
end HigherReconstruction.DiagonalComparison
