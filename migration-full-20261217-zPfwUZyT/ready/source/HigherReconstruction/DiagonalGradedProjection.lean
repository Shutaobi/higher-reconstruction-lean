import HigherReconstruction.DiagonalGradedKoszul

/-! # The literal symbol projection is an integer-graded acyclic cover -/
namespace HigherReconstruction.DiagonalForms
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower
variable (F : P k I)
open DiagonalSymbolProjection
variable [CharZero k]

theorem project_smul (r : Coeff k I) (x : Obj k I) :
    projectEnd F (r • x) = r • projectEnd F x := by
  rw [← IsScalarTower.algebraMap_smul (S k I) r x, smul_base]
  exact (literalReduction F).scalar (put r) x

def projectAt (n : ℤ) : slice k I n →ₗ[Coeff k I] forms k I n where
  toFun x := ⟨projectEnd F x.val,project_degree F x.property⟩
  map_add' x y := Subtype.ext (project_add F x.val y.val)
  map_smul' r x := Subtype.ext (project_smul F r x.val)

def projection : Chain (endComplex (embedPotential F)) (complex F) where
  app := projectAt F
  comm _ x := Subtype.ext (projectEnd_chain F x.val)

def liftAt {n : ℤ} (x : (complex F).X n) : (endComplex (embedPotential F)).X n :=
  ⟨liftEnd F x.val,lift_degree F x.property⟩

theorem section_at {n : ℤ} (x : (complex F).X n) :
    (projection F).app n (liftAt F x) = x :=
  Subtype.ext (project_liftEnd F x.val)

theorem lift_closed {n : ℤ} {x : (complex F).X n} (h : (complex F).d n x = 0) :
    (endComplex (embedPotential F)).d n (liftAt F x) = 0 := by
  apply Subtype.ext
  exact closed_lift F (show koszul F x.val = 0 from congrArg Subtype.val h)

theorem cut_preimage {n : ℤ} (x : (endComplex (embedPotential F)).X (n+1))
    (h : (endComplex (embedPotential F)).d (n+1) x = 0)
    (e : (projection F).app (n+1) x = 0) :
    ∃ y, (endComplex (embedPotential F)).d n y = x := by
  obtain ⟨z,hz,_⟩ := project_exact F x.val (congrArg Subtype.val h) (congrArg Subtype.val e)
  exact ⟨⟨cut n z,cut_degree n z⟩,Subtype.ext (lift_primitive F x.property hz)⟩

theorem projection_cover : Cover (projection F) := by
  constructor
  · intro n x
    exact ⟨liftAt F x, section_at F x⟩
  · intro n x h e
    obtain ⟨y,hy⟩ := cut_preimage F x h e
    have hc : (complex F).d n ((projection F).app n y) = 0 := by
      rw [(projection F).comm,hy,e]
    refine ⟨y-liftAt F ((projection F).app n y),?_,?_⟩
    · rw [map_sub,hy,lift_closed F hc,sub_zero]
    · rw [map_sub,section_at,sub_self]

#print axioms project_smul
#print axioms projection_cover
end
end HigherReconstruction.DiagonalForms
