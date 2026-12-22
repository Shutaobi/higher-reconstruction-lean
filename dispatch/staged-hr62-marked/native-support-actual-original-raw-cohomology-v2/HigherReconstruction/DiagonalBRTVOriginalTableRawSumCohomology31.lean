import HigherReconstruction.DiagonalMoritaCompose
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumBoundary31

/-! The actual full-grade quotient comparison, induced by the
original degrees, cycle inclusion and exact preceding boundary
read. It is not an isomorphism chosen from a dimension equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita HigherReconstruction.HHBarMap.DGSide
open DiagonalClasses (cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

abbrev actualTableRawSumH31 (A B : S) (n : ℤ) :=
  At.H (actualTableRawSumGrade31 T A B) (actualTableRawSumD31 T A B) n

private def actualTableRawSumHMap31 (A B : S) (n : ℤ) :
    T.Hom A B n →ₗ[k] actualTableRawSumH31 T A B n := by
  let p := (actualTableRawSumBoundaries31 T A B n).mkQ.comp
    (actualTableRawSumCycleEquiv31 T A B n).toLinearMap
  refine (exacts (T.hom A B) n).liftQ p ?_
  intro x hx
  exact (actualTableRawSumBoundary_iff31 T A B n x).mpr
    ((Submodule.Quotient.mk_eq_zero _).mpr hx)

private theorem actualTableRawSumHMap_cls31 (A B : S) (n : ℤ) (x : cycles (T.hom A B) n) :
    actualTableRawSumHMap31 T A B n (cls (T.hom A B) n x) =
      (actualTableRawSumBoundaries31 T A B n).mkQ (actualTableRawSumCycleEquiv31 T A B n x) :=
  rfl

def actualTableRawSumHCohomEquiv31 (A B : S) (n : ℤ) :
    T.Hom A B n ≃ₗ[k] actualTableRawSumH31 T A B n := by
  let p := actualTableRawSumHMap31 T A B n
  refine LinearEquiv.ofBijective p ⟨?_,?_⟩
  · intro x y hxy
    have hz : p (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    obtain ⟨z,hz'⟩ := (exacts (T.hom A B) n).mkQ_surjective (x-y)
    have he : cls (T.hom A B) n z = x-y := hz'
    have h0 : p (cls (T.hom A B) n z) = 0 := (congrArg p he).trans hz
    exact sub_eq_zero.mp (he.symm.trans ((actualTableRawSumBoundary_iff31 T A B n z).mp
      ((actualTableRawSumHMap_cls31 T A B n z).symm.trans h0)))
  · intro y
    obtain ⟨x,hx⟩ := (actualTableRawSumBoundaries31 T A B n).mkQ_surjective y
    obtain ⟨z,rfl⟩ := (actualTableRawSumCycleEquiv31 T A B n).surjective x
    exact ⟨cls (T.hom A B) n z,(actualTableRawSumHMap_cls31 T A B n z).trans hx⟩

theorem actualTableRawSumHCohomEquiv_cls31 (A B : S) (n : ℤ) (x : cycles (T.hom A B) n) :
    actualTableRawSumHCohomEquiv31 T A B n (cls (T.hom A B) n x) =
      (actualTableRawSumBoundaries31 T A B n).mkQ (actualTableRawSumCycleEquiv31 T A B n x) :=
  actualTableRawSumHMap_cls31 T A B n x

#print axioms actualTableRawSumHCohomEquiv31
#print axioms actualTableRawSumHCohomEquiv_cls31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
