import HigherReconstruction.PeifferLiteralTaylorTripleExpansion31
import HigherReconstruction.PeifferLiteralNativeTaylorGammaAllInputCycle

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










/-- Compare the actual Taylor word in the same balanced quotient on every
original degree-zero input, by multilinearity and its supported coordinates. -/
theorem actualNativeRawTernary_balanced31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let W := W₁
    let t := actualPeifferTaylorChoice i
    actualBalancedRead W (actualNativeRawTernary i x y z) =
      ((balanced W).representative t t).val x y z := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let t := actualPeifferTaylorChoice i
  let B := ((balanced W).representative t t).val
  let L := actualBalancedRead W
  have eh (p : A₁) (j : T.J) (hj : j ∈ (E p).support) : T.M.g j = -1 := by
    have hE : E p ∈ T.M.zeroLetters := by
      change ((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm p).val ∈ T.M.zeroLetters
      exact ((LinearEquiv.ofBijective T.M.zeroCoordinates T.coords).symm p).property
    exact (T.M.mem_zeroLetters _).mp hE j hj
  change L ((E x).sum (fun a r => r • (E y).sum (fun b s =>
    s • (E z).sum (fun c u => u • F (letter (T.M.m [a,b,c])))))) = B x y z
  calc
    _ = (E x).sum (fun a r => r • (E y).sum (fun b s =>
        s • (E z).sum (fun c u => u • L (F (letter (T.M.m [a,b,c])))))) := by
      simp only [Finsupp.sum, map_sum, map_smul]
    _ = (E x).sum (fun a r => r • (E y).sum (fun b s =>
        s • (E z).sum (fun c u => u • B (T.M.proj (Finsupp.single a 1))
          (T.M.proj (Finsupp.single b 1)) (T.M.proj (Finsupp.single c 1))))) := by
      apply Finsupp.sum_congr
      intro a ha
      apply congrArg ((E x) a • ·)
      apply Finsupp.sum_congr
      intro b hb
      apply congrArg ((E y) b • ·)
      apply Finsupp.sum_congr
      intro c hc
      exact congrArg ((E z) c • ·) (actual_native_raw_m₃_gamma i a b c
        (eh x a ha) (eh y b hb) (eh z c hc))
    _ = _ := by
      have h := (literal_projected_trilinear_sum31 T.M.proj B (E x) (E y) (E z)).symm
      simpa only [E, HHPrimitive.Rebase.proj_section] using h

#print axioms actualNativeRawTernary_balanced31

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
end
