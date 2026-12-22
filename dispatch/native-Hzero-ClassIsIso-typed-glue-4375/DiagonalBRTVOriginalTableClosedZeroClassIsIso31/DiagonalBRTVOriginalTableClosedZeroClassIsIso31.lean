import HigherReconstruction.DiagonalBRTVOriginalTableClosedHZeroReadback31

/-! Independent category-level IsIso from a typed ordinary H⁰ class. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (onCycles)
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable (L : Table.{u,v,w} k S) (M : Table.{u,v,a} k T)

def originalTypedClassArrow31 {A B : S} (z : L.ZMap A B 0) :
    (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩ := degreeZero z

theorem closedHZeroReadbackFunctor_classIsIso31 (E : ClosedHZeroReadback31 L M) {A B : S}
    (z : L.ZMap A B 0) (h : M.Invertible (degreeZero (onCycles (E.chain A B) 0 z))) :
    IsIso ((closedHZeroReadbackFunctor31 E).map (originalTypedClassArrow31 L z)) := by
  have he := closedHZeroReadbackFunctor31_class E z
  change (closedHZeroReadbackFunctor31 E).map (originalTypedClassArrow31 L z) =
    originalTypedClassArrow31 M (onCycles (E.chain A B) 0 z) at he
  rw [he]
  exact (originalHZero_isIso_iff31 M (A:=E.obj A) (B:=E.obj B)
    (degreeZero (onCycles (E.chain A B) 0 z))).mpr h

#print axioms originalTypedClassArrow31
#print axioms closedHZeroReadbackFunctor_classIsIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
