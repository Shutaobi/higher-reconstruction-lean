import HigherReconstruction.HHBarCharActualAuxiliaryPostDerivedReads
import HigherReconstruction.DiagonalDGAClasses

/-! Literal postcomposition under native derived restriction. The
actual terminal natural arrow is the old map restricted and then
followed by the specified resolution map. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.Morphism

open DiagonalRight DiagonalTower DiagonalTensor DiagonalEnriched DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
  (α : Morphism φ A L) {M N J : ModuleR L.source}
  (j : Natural N J) (U : Resolution (α.res J))

theorem actualDerived_post_apply (m : ℤ) (z : (maps M N).X m) :
    (α.derived M U).app m ((postLinear M j).app m z) =
      (postLinear (α.res M) (U.unit.comp (α.resNat j))).app m
        ((α.resMaps M N).app m z) := by
  apply graded_ext
  intro X q t e y
  cases X
  calc
    _ = (U.unit.atObj ()).app t (((postLinear M j).app m z).val () q t ⟨e⟩ y) :=
      α.actualDerived_fixed_eval M U m ((postLinear M j).app m z) e y
    _ = (U.unit.atObj ()).app t ((j.atObj ()).app t (z.val () q t ⟨e⟩ y)) :=
      congrArg ((U.unit.atObj ()).app t) (actualPostLinear_eval j m z () e y)
    _ = ((U.unit.comp (α.resNat j)).atObj ()).app t
        (((α.resMaps M N).app m z).val () q t ⟨e⟩ y) := rfl
    _ = _ := (actualPostLinear_eval (U.unit.comp (α.resNat j)) m
      ((α.resMaps M N).app m z) () e y).symm

theorem actualDerived_post_onH (m : ℤ) (z : H (maps M N) m) :
    onH (α.derived M U) m (reduceH φ (maps M J) m (onH (postLinear M j) m z)) =
    onH (postLinear (α.res M) (U.unit.comp (α.resNat j))) m
      (onH (α.resMaps M N) m (reduceH φ (maps M N) m z)) := by
  obtain ⟨z,rfl⟩ := (exacts (maps M N) m).mkQ_surjective z
  simp only [reduceH_cls,onH_cls]
  apply congrArg (cls (maps (α.res M) U.J) m)
  exact Subtype.ext (α.actualDerived_post_apply j U m z.val)

#print axioms actualDerived_post_apply
#print axioms actualDerived_post_onH
end HigherReconstruction.DiagonalDGA.Morphism
