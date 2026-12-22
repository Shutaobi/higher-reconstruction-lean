import HigherReconstruction.DiagonalBRTVOriginalTableRawSumCycles31

/-! Exactly the same original boundary is obtained on the real
direct sum: the witness comes from the immediately preceding
grade, not from an arbitrary unreduced cochain sum. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita HigherReconstruction.HHBarMap.DGSide
open DiagonalClasses (cycles cls exacts)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)

abbrev actualTableRawSumBoundaries31 (A B : S) (n : ℤ) :=
  At.boundaries (actualTableRawSumGrade31 T A B) (actualTableRawSumD31 T A B) n

theorem actualTableRawSumBoundary_iff_succ31 (A B : S) (m : ℤ) (x : cycles (T.hom A B) (m+1)) :
    (actualTableRawSumBoundaries31 T A B (m+1)).mkQ (actualTableRawSumCycleEquiv31 T A B (m+1) x) = 0
      ↔ cls (T.hom A B) (m+1) x = 0 := by
  have h₀ : cls (T.hom A B) (m+1) x = 0 ↔ x ∈ exacts (T.hom A B) (m+1) :=
    Submodule.Quotient.mk_eq_zero _
  rw [At.zero_iff,show m+1-1=m by omega,h₀]
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨y,rfl⟩ := hw
    have h₁ : actualTableRawSumIn31 T A B (m+1) ((T.hom A B).d m y) =
        actualTableRawSumIn31 T A B (m+1) x.val :=
      (actualTableRawSumD_at31 T A B m y).symm.trans
        (he.trans (actualTableRawSumCycleEquiv_val31 T A B (m+1) x))
    exact (DiagonalEnriched.boundary_at (D:=T.hom A B) (n:=m) x.val).mpr
      ⟨y,actualTableRawSumIn_injective31 T A B (m+1) h₁⟩
  · intro h
    obtain ⟨y,hy⟩ := (DiagonalEnriched.boundary_at (D:=T.hom A B) (n:=m) x.val).mp h
    refine ⟨actualTableRawSumIn31 T A B m y,⟨y,rfl⟩,?_⟩
    exact (actualTableRawSumD_at31 T A B m y).trans
      ((congrArg (actualTableRawSumIn31 T A B (m+1)) hy).trans
        (actualTableRawSumCycleEquiv_val31 T A B (m+1) x).symm)

theorem actualTableRawSumBoundary_iff31 (A B : S) (n : ℤ) (x : cycles (T.hom A B) n) :
    (actualTableRawSumBoundaries31 T A B n).mkQ (actualTableRawSumCycleEquiv31 T A B n x) = 0
      ↔ cls (T.hom A B) n x = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, m+1=n := ⟨n-1,by omega⟩
  exact actualTableRawSumBoundary_iff_succ31 T A B m x

#print axioms actualTableRawSumBoundary_iff_succ31
#print axioms actualTableRawSumBoundary_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
