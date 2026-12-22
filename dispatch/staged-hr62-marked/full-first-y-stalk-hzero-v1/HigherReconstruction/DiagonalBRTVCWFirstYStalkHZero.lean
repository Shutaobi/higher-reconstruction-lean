import HigherReconstruction.DiagonalBRTVCWBoundedFirstY
import HigherReconstruction.DiagonalBRTVSYStalkFirstThetaStalkSupport

/-! Exact H⁰ comparison between the untruncated first Yoneda Hom on the
literal bounded stalks and the first endpoint category already defined.
This uses vanishing in every negative degree and the only surviving
outgoing row, not a new quotient or an ordinary qAc cohomology reader. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkHZero
open DiagonalTower (Chain)
open DiagonalClasses (H cycles exacts cls)
open DiagonalEnriched (boundaries boundary_at)
open StalkBounded (object)
open BoundedFirstY (cochain)
open FirstThetaStalkSupport (negative_zero degreeZero_ext degreeOne_ext degreeZeroEquiv)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

/-- Both native differentials are literally zero in the degree-zero
stalk complex, so their two internal summands vanish on all arities. -/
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
    BoundedFirstY.differential k (A:=object M) (B:=object N) 0 a 1 0 =
      outgoingZero k (M:=M) (N:=N) (a 0 0) := by
  change (BoundedInternal.internal k (A:=object M) (B:=object N) 0 a +
    BoundedExterior.exterior k (A:=object M) (B:=object N) 0 a) 1 0 = _
  rw [stalk_internal_zero, zero_add]
  exact BoundedExterior.exterior_zero_one k a 0

local notation "Y₀" => cochain k (object M) (object N)

theorem boundary_zero (a : BoundedTheta.Carrier k (object M) (object N) 0)
    (ha : a ∈ boundaries Y₀ 0) : a = 0 := by
  change a ∈ boundaries Y₀ ((-1)+1) at ha
  obtain ⟨x, hx⟩ := (boundary_at a).1 ha
  rw [negative_zero k (by omega : (-1 : ℤ) < 0) x, map_zero] at hx
  exact hx.symm

private def readCycle (M N : Coh R) :
    cycles Y₀ 0 →ₗ[k] FirstTheta.Closed k M N :=
  ((degreeZeroEquiv k M N).toLinearMap.comp (cycles Y₀ 0).subtype).codRestrict
    (FirstTheta.Closed k M N) (by
      intro z
      refine LinearMap.mem_ker.mpr ?_
      have hz := LinearMap.mem_ker.mp z.property
      have h := congrFun (congrFun hz 1) 0
      change BoundedFirstY.differential k (A:=object M) (B:=object N) 0 z.val 1 0 = 0 at h
      exact (stalk_d_read k z.val).symm.trans h)

private def extendCycle (M N : Coh R) : FirstTheta.Closed k M N →ₗ[k] cycles Y₀ 0 :=
  ((degreeZeroEquiv k M N).symm.toLinearMap.comp (FirstTheta.Closed k M N).subtype).codRestrict
    (cycles Y₀ 0) (by
      intro a
      apply LinearMap.mem_ker.mpr
      apply degreeOne_ext k
      change BoundedFirstY.differential k (A:=object M) (B:=object N) 0
        ((degreeZeroEquiv k M N).symm a.val) 1 0 = 0
      rw [stalk_d_read]
      exact LinearMap.mem_ker.mp a.property)

private def readClass (M N : Coh R) : H Y₀ 0 →ₗ[k] FirstTheta.Closed k M N :=
  (exacts Y₀ 0).liftQ (readCycle k M N) (by
    intro z hz
    apply LinearMap.mem_ker.mpr
    have hz0 : z = 0 := Subtype.ext (boundary_zero k z.val hz)
    rw [hz0, map_zero])

/-- The H⁰ of the full first Hom at two native stalks, with its actual
equivalence to normalized commutator cycles. -/
def hZeroEquiv (M N : Coh R) : H Y₀ 0 ≃ₗ[k] FirstTheta.Closed k M N where
  toFun := readClass k M N
  invFun := (cls Y₀ 0).comp (extendCycle k M N)
  left_inv z := by
    obtain ⟨y, rfl⟩ := (exacts Y₀ 0).mkQ_surjective z
    change cls Y₀ 0 (extendCycle k M N (readCycle k M N y)) = cls Y₀ 0 y
    apply congrArg (cls Y₀ 0)
    apply Subtype.ext
    exact degreeZero_ext k rfl
  right_inv a := by
    apply Subtype.ext
    rfl
  map_add' := (readClass k M N).map_add
  map_smul' := (readClass k M N).map_smul

/-- Checking the arrow does not select a different isomorphism of its
domain or codomain. Its quotient representative is the literal Theta. -/
theorem hZeroEquiv_theta (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    hZeroEquiv k M N (BoundedFirstY.thetaClass k (A:=object M) (B:=object N) f) =
      FirstTheta.thetaChain k f := by
  apply Subtype.ext
  rfl

#print axioms stalk_d_read
#print axioms boundary_zero
#print axioms hZeroEquiv
#print axioms hZeroEquiv_theta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstYStalkHZero
end
