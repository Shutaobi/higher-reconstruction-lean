import HigherReconstruction.DiagonalBRTVCWBoundedFirstY
import HigherReconstruction.DiagonalBRTVSYStalkFirstThetaStalkSupport
import HigherReconstruction.DiagonalBRTVCWDegreeZeroBoundary

/-! Linear facts for the true first Yoneda Hom complex on native
degree-zero stalks, stated before forming a cohomology equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkLinear
open DiagonalTower (Cochain)
open DiagonalEnriched (boundaries)
open StalkBounded (object)
open FirstThetaStalkSupport (negative_zero)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

abbrev stalkCochain (M N : Coh R) : Cochain.{u,u} k :=
  BoundedFirstY.cochain k (object M) (object N)

theorem stalk_internal_zero (q : ℤ)
    (a : BoundedTheta.Carrier k (object M) (object N) q) :
    BoundedInternal.internal k (A:=object M) (B:=object N) q a = 0 := by
  funext p i
  have hs : BoundedSourceTensor.sourceD k (object M) p i = 0 := by
    have hz : (object M).cochain.d i = 0 := rfl
    rw [BoundedSourceTensor.sourceD, hz, map_zero]
  have ht : BoundedInternal.postD k (object N) q p i = 0 := by
    have hz : (object N).cochain.d (BoundedCoh.target i (BoundedTheta.effectiveDegree q p)) = 0 := rfl
    rw [BoundedInternal.postD, hz, LinearMap.comp_zero, map_zero]
  simp only [BoundedInternal.internal, hs, ht, LinearMap.zero_comp, LinearMap.comp_zero,
    smul_zero, sub_zero, Pi.zero_apply]

theorem stalk_d_read (a : BoundedTheta.Carrier k (object M) (object N) 0) :
    (stalkCochain k M N).d 0 a 1 0 = outgoingZero k (M:=M) (N:=N) (a 0 0) := by
  have he : (stalkCochain k M N).d 0 a = BoundedExterior.exterior k (A:=object M) (B:=object N) 0 a := by
    change BoundedInternal.internal k (A:=object M) (B:=object N) 0 a +
      BoundedExterior.exterior k (A:=object M) (B:=object N) 0 a = _
    rw [stalk_internal_zero]
    exact zero_add _
  exact (congrArg (fun g : (stalkCochain k M N).X (0+1) => g 1 0) he).trans
    (BoundedExterior.exterior_zero_one k a 0)

private theorem from_zero_witness (D : Cochain.{u,u} k) {i j : ℤ}
    (h : i+1 = j) (a : D.X j) (ha : HEq (D.d i (0 : D.X i)) a) : a = 0 := by
  subst j
  have hz := eq_of_heq ha
  rw [map_zero] at hz
  exact hz.symm

theorem boundary_zero (a : (stalkCochain k M N).X 0)
    (ha : a ∈ boundaries (stalkCochain k M N) 0) : a = 0 := by
  obtain ⟨x,hx⟩ := (CWDegreeZeroBoundary.boundary_at_zero (stalkCochain k M N) a).1 ha
  have hx0 : x = 0 := negative_zero k (M:=M) (N:=N) (by omega : (-1 : ℤ) < 0) x
  rw [hx0] at hx
  exact from_zero_witness k (stalkCochain k M N) (i:=(-1)) (j:=0) (by omega) a hx

#print axioms stalk_d_read
#print axioms boundary_zero
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkLinear
end
