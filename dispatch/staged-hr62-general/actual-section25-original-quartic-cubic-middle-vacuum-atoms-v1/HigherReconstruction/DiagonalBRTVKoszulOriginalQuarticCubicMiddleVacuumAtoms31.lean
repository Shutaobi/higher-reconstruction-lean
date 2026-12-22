import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticOuterCuts31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticM3Target31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicMiddleVacuum31

/-! The two actual quartic entries that consume the first cubic block
with a middle vacuum. The original signed q31 uses its F3, and the
original j1 uses its m3. No assertion about the other six entries. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

private theorem originalCubicMiddleVacuum_frameRead31 {p r u v a : ℤ}
    (eu : p+(0:ℤ)=u+1) (ev : (0:ℤ)+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1)
    (x : J I p → k) (z : J I r → k) :
    koszulTransferF331 A eu ev el er x (Pi.single (vacuumColumn I) 1) z = 0 ∧
      koszulTransferM331 A eu ev el er x (Pi.single (vacuumColumn I) 1) z = 0 := by
  have hp : p = u+1 := (add_zero p).symm.trans eu
  have hr : r = v+1 := (zero_add r).symm.trans ev
  subst p
  subst r
  exact originalTransferCubic_middleUnit31 A el x z

theorem originalQuarticTerms_cubicMiddleVacuum_q31_j131 {p r s n : ℤ}
    (G : KoszulQuarticDegreeFrame31 p 0 r s n)
    (x : J I p → k) (z : J I r → k) (w : J I s → k) :
    let T := actualKoszulQuarticWordTerms31 A G x (Pi.single (vacuumColumn I) 1) z w
    T.q31 = 0 ∧ T.j1 = 0 := by
  let y : J I 0 → k := Pi.single (vacuumColumn I) 1
  have exy := G.xy
  have eyz := G.yz
  have el := G.xyz
  have ht := G.total
  have er : p+(G.v+1)=(G.a+1)+1 := by omega
  have et : G.a+s=n+1 := by omega
  have ej : (G.a+1)+s=(n+1)+1 := by omega
  have hz := originalCubicMiddleVacuum_frameRead31 A exy eyz el er x z
  constructor
  · change koszulQuarticOuterRear31 A exy eyz el er et x y z w = 0
    rw [koszulQuarticOuterRear31,hz.1,map_zero,LinearMap.zero_apply,smul_zero]
  · change koszulQuarticM3TargetLeft31 A exy eyz el er ej x y z w = 0
    calc
      _ = koszulF2FirstLinear31 A ej w 0 := by
        rw [koszulQuarticM3TargetLeft31,hz.2,koszulF2FirstLinear_read31]
      _ = 0 := map_zero _

#print axioms originalQuarticTerms_cubicMiddleVacuum_q31_j131
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
