import HigherReconstruction.DiagonalPositiveScalars

/-! # The kernel has representatives of strictly positive exterior degree -/
namespace HigherReconstruction.DiagonalZero
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower DiagonalForms KoszulExteriorCone DiagonalExterior
variable (F : P k I)
open DiagonalClasses DiagonalComparison DiagonalEnriched
variable [CharZero k]

open LaurentEvaluateOne

def primitive (i : Option I) : (complex F).X (-1) :=
  ⟨AddMonoidAlgebra.single (-1:ℤ) (1 : P k I) •
    ExteriorAlgebra.ι (Target k I) (Pi.single i 1 : TargetVectors k I),
    Form.smul (Mono.single (1 : P k I) (-1) (show (2:ℤ) * (-1) = -2 by decide))
      (Form.letter (A := P k I) (show Axis k I 1 (Pi.single i 1) from .coord i))⟩

theorem d_primitive (i : Option I) :
    ((complex F).d (-1) (primitive F i)).val = constMap k I (g F i) := by
  rw [d_apply,primitive,map_smul,DiagonalWick.koszul,CliffordAlgebra.contractLeft_ι,row_basis,
    g_weight,Algebra.algebraMap_eq_smul_one]
  have h := smul_smul (AddMonoidAlgebra.single (-1:ℤ) (1 : P k I) : Target k I)
    (AddMonoidAlgebra.single (1:ℤ) (g F i) : Target k I) (1 : targetExt k I)
  refine h.trans ?_
  rw [AddMonoidAlgebra.single_mul_single,
    neg_add_cancel,one_mul,const_single]

theorem as_boundary {n t : ℤ} (x : (complex F).X n) (w : (complex F).X t)
    (e : t+1=n) (h : ((complex F).d t w).val = x.val) :
    x ∈ boundaries (complex F) n := by
  subst n
  exact (boundary_at x).mpr ⟨w,Subtype.ext h⟩

theorem g_killed (i : Option I) : scalars F (g F i) = 0 := by
  change cls0 F (constant F (g F i)) = 0
  rw [← map_zero (cls0 F)]
  apply (cls_eq _ _).mpr
  change (constant F (g F i)).val - 0 ∈ boundaries (complex F) 0
  rw [sub_zero]
  exact as_boundary F _ (primitive F i) (by decide) (d_primitive F i)

theorem contact_killed : contact F ≤ RingHom.ker (scalars F) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact g_killed F i

def split : T F →+* A F := Ideal.Quotient.lift (contact F) (scalars F) (contact_killed F)

theorem split_right (a : T F) : quotient F (split F a) = a := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact quotient_scalars F a

theorem positive_representative (a : A F) (h : quotient F a = 0) :
    ∃ x : Z F, cls0 F x = a ∧ aug x.val.val = 0 := by
  obtain ⟨z,rfl⟩ := (exacts (complex F) 0).mkQ_surjective a
  rw [quotient_cls] at h
  let c := vacuum k I z.val.val
  have hc : scalars F c = 0 := contact_killed F (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨z-constant F c,?_,?_⟩
  · rw [map_sub,show cls0 F (constant F c) = 0 from hc,sub_zero]
  · change aug (z.val.val - constMap k I c) = 0
    rw [map_sub,vacuum_exact F z,const_aug,sub_self]

#print axioms d_primitive
#print axioms split_right
#print axioms positive_representative
end
end HigherReconstruction.DiagonalZero
