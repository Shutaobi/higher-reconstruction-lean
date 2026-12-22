import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDifferential31

/-! Same cycles after passing the literal selected cochain degree to
its actual direct-sum submodule. Both directions use the real grade
coordinate and the real d, not a chosen dimension/basis of H. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita HigherReconstruction.HHBarMap.DGSide
open DiagonalClasses (cycles)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

abbrev actualTableRawSumCycles31 (A B : S) (n : ℤ) :=
  At.cycles (actualTableRawSumGrade31 T A B) (actualTableRawSumD31 T A B) n

theorem actualTableRawSumIn_injective31 (A B : S) (n : ℤ) :
    Function.Injective (actualTableRawSumIn31 T A B n) :=
  (show Function.LeftInverse (actualTableRawSumRead31 T A B n)
    (actualTableRawSumIn31 T A B n) from actualTableRawSum_read_same31 T A B n).injective

def actualTableRawSumCycleIn31 (A B : S) (n : ℤ) :
    cycles (T.hom A B) n →ₗ[k] actualTableRawSumCycles31 T A B n :=
  ((actualTableRawSumIn31 T A B n).comp (cycles (T.hom A B) n).subtype).codRestrict _
    (fun z => by
      refine ⟨⟨z.val,rfl⟩,?_⟩
      change actualTableRawSumD31 T A B (actualTableRawSumIn31 T A B n z.val) = 0
      have hz : (T.hom A B).d n z.val = 0 := z.property
      rw [actualTableRawSumD_at31,hz,map_zero])

theorem actualTableRawSumCycleIn_bij31 (A B : S) (n : ℤ) :
    Function.Bijective (actualTableRawSumCycleIn31 T A B n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact actualTableRawSumIn_injective31 T A B n
      (congrArg (fun z : actualTableRawSumCycles31 T A B n => z.val) h)
  · intro w
    obtain ⟨a,ha⟩ : ∃ a, actualTableRawSumIn31 T A B n a = w.val := w.property.1
    have hw : actualTableRawSumD31 T A B w.val = 0 := w.property.2
    have h₁ : actualTableRawSumIn31 T A B (n+1) ((T.hom A B).d n a) = 0 :=
      (actualTableRawSumD_at31 T A B n a).symm.trans
        ((congrArg (actualTableRawSumD31 T A B) ha).trans hw)
    have h₂ : (T.hom A B).d n a = 0 :=
      actualTableRawSumIn_injective31 T A B (n+1) (h₁.trans (map_zero _).symm)
    exact ⟨⟨a,h₂⟩,Subtype.ext ha⟩

def actualTableRawSumCycleEquiv31 (A B : S) (n : ℤ) :
    cycles (T.hom A B) n ≃ₗ[k] actualTableRawSumCycles31 T A B n :=
  LinearEquiv.ofBijective (actualTableRawSumCycleIn31 T A B n)
    (actualTableRawSumCycleIn_bij31 T A B n)

theorem actualTableRawSumCycleEquiv_val31 (A B : S) (n : ℤ) (x : cycles (T.hom A B) n) :
    (actualTableRawSumCycleEquiv31 T A B n x).val = actualTableRawSumIn31 T A B n x.val :=
  rfl

#print axioms actualTableRawSumCycleIn_bij31
#print axioms actualTableRawSumCycleEquiv31
#print axioms actualTableRawSumCycleEquiv_val31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
