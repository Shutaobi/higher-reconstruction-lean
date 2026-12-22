import HigherReconstruction.DiagonalBRTVOriginalTableRawSumCohomology31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDegreeRules31

/-! The canonical degreewise cohomology comparison sends the original
identity and actual closed-composite classes to their literal raw
sum representatives. The degree transport and source order remain
visible; no arbitrary isomorphism of cohomology spaces is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S) {A B C : S}

theorem actualTableRawSumCycleEquiv_one_val31 (A : S) :
    (actualTableRawSumCycleEquiv31 T A A 0 ⟨T.id A,T.closed A⟩).val =
      actualTableRawSumId31 T A :=
  rfl

theorem actualTableRawSumCycleEquiv_zcomp_val31 {i j n : ℤ} (e : i+j=n)
    (a : T.ZMap B C i) (b : T.ZMap A B j) :
    (actualTableRawSumCycleEquiv31 T A C n (T.zcomp e a b)).val =
      actualTableRawSumMul31 T (actualTableRawSumCycleEquiv31 T B C i a).val
        (actualTableRawSumCycleEquiv31 T A B j b).val := by
  rw [actualTableRawSumCycleEquiv_val31,actualTableRawSumCycleEquiv_val31,actualTableRawSumCycleEquiv_val31]
  exact (actualTableRawSumMul_at_to31 T e a.val b.val).symm

theorem actualTableRawSumHCohomEquiv_one31 (A : S) :
    actualTableRawSumHCohomEquiv31 T A A 0 (T.ident A) =
      (actualTableRawSumBoundaries31 T A A 0).mkQ
        (actualTableRawSumCycleEquiv31 T A A 0 ⟨T.id A,T.closed A⟩) :=
  actualTableRawSumHCohomEquiv_cls31 T A A 0 ⟨T.id A,T.closed A⟩

theorem actualTableRawSumHCohomEquiv_comp31 {i j n : ℤ} (e : i+j=n)
    (a : T.ZMap B C i) (b : T.ZMap A B j) :
    actualTableRawSumHCohomEquiv31 T A C n (T.comp e (cls (T.hom B C) i a) (cls (T.hom A B) j b)) =
      (actualTableRawSumBoundaries31 T A C n).mkQ
        (actualTableRawSumCycleEquiv31 T A C n (T.zcomp e a b)) := by
  rw [T.comp_cls,actualTableRawSumHCohomEquiv_cls31]

#print axioms actualTableRawSumCycleEquiv_one_val31
#print axioms actualTableRawSumCycleEquiv_zcomp_val31
#print axioms actualTableRawSumHCohomEquiv_one31
#print axioms actualTableRawSumHCohomEquiv_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
