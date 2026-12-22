import HigherReconstruction.PeifferLiteralNativeTaylorGammaCoefficientJoin

/-! The actual selected raw ternary output on all even inputs, using the original supported zero coordinates. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










/-- Direct finite expansion of the actual chosen raw native ternary,
without referring to the balanced or BKS cocycle on the right side. -/
def actualNativeRawTernary (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    (Corner.data (C R M) k).Q := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  exact (E x).sum (fun a r => r • (E y).sum (fun b s =>
    s • (E z).sum (fun c t => t • F (letter (T.M.m [a,b,c])))))

/-- The genuine all-input expanded native value remains an actual
degree −1 cycle, using only supported original coordinates and the
verified chosen basis cycle. -/
theorem actualNativeRawTernary_closed (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    actualNativeRawTernary i x y z ∈ (Corner.data (C R M) k).piece 1 ⊓ LinearMap.ker (Corner.data (C R M) k).d := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let U := W.piece 1 ⊓ LinearMap.ker W.d
  have hE (p : A₁) (j : T.J) (hj : j ∈ (E p).support) : T.M.g j = -1 := by
    have hm : E p ∈ T.M.zeroLetters := by
      change ((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm p).val ∈ T.M.zeroLetters
      exact ((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm p).property
    exact (T.M.mem_zeroLetters _).mp hm j hj
  change (E x).sum (fun a r => r • (E y).sum (fun b s =>
    s • (E z).sum (fun c t => t • F (letter (T.M.m [a,b,c]))))) ∈ U
  unfold Finsupp.sum
  apply U.sum_mem
  intro a ha
  apply U.smul_mem
  apply U.sum_mem
  intro b hb
  apply U.smul_mem
  apply U.sum_mem
  intro c hc
  apply U.smul_mem
  obtain ⟨q,hq,hclosed⟩ := actual_native_raw_basis_cycle i a b c (hE x a ha) (hE y b hb) (hE z c hc)
  rw [← hq]
  exact ⟨q.property,hclosed⟩

#print axioms actualNativeRawTernary_closed
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
