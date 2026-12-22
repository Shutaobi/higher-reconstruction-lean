import D5ActualCechOpenRepresentableOpenMap
import D5ActualCechOpenRepresentableEvalRead
import D5ActualOriginalCechStacksAllTupleDrop

/-! Precomposition on the actual free representables evaluates to
restriction on sections. The specialization here uses the literal
deletion face of the six original opens, including repeated tuples. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue

universe u

theorem nativeActualOpenFreeRepresentableEval_precomp
    {X : Scheme.{u}} {U V : X.Opens} (h : V ⟶ U)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val)
    (g : nativeActualOpenFreeRepresentable U ⟶ M) :
    nativeActualOpenFreeRepresentableEval V M (nativeActualOpenFreeRepresentableOpenMap h ≫ g) =
      M.map h.op (nativeActualOpenFreeRepresentableEval U M g) := by
  let j := nativeActualOpenFreeRepresentableOpenMap h
  have hj : j.app (op V) (nativeActualOpenFreeRepresentableGenerator V) = Finsupp.single h 1 := by
    change (nativeActualOpenFreeRepresentableOpenMap h).app (op V) (Finsupp.single (𝟙 V) 1) = _
    rw [nativeActualOpenFreeRepresentableOpenMap_single, Category.id_comp]
  change g.app (op V) (j.app (op V) (nativeActualOpenFreeRepresentableGenerator V)) = _
  rw [hj]
  exact nativeActualOpenFreeRepresentableEval_read_one U M g (op V) h

theorem nativeD5OriginalCechTupleFreeRepresentableFace_eval
    (K : Type u) [Field K] [CharZero K] {n : ℕ}
    (t : Fin ((n + 1) + 1) → Fin 6) (j : Fin ((n + 1) + 1))
    (M : PresheafOfModules.{u} (literalSixChartScheme K).ringCatSheaf.val)
    (g : nativeActualOpenFreeRepresentable (nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove)) ⟶ M) :
    nativeActualOpenFreeRepresentableEval (nativeD5OriginalCechTupleOpen K t) M
        (nativeActualOpenFreeRepresentableOpenMap (nativeD5OriginalCechAllTupleDrop K t j) ≫ g) =
      M.map (nativeD5OriginalCechAllTupleDrop K t j).op
        (nativeActualOpenFreeRepresentableEval (nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove)) M g) :=
  nativeActualOpenFreeRepresentableEval_precomp (nativeD5OriginalCechAllTupleDrop K t j) M g

#print axioms nativeActualOpenFreeRepresentableEval_precomp
#print axioms nativeD5OriginalCechTupleFreeRepresentableFace_eval
end HigherReconstruction.D5ActualAffine
end
