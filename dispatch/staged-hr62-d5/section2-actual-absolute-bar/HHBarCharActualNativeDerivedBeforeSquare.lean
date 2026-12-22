import HigherReconstruction.HHBarCharActualAuxiliaryPostDerivedReads
import HigherReconstruction.DiagonalDGAClasses

/-! Native derived restriction commutes with precomposition by the
same supplied natural map. Both sides retain the actual derived
chain's target and every original degree slot. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA.Morphism

open DiagonalRight DiagonalTower DiagonalTensor DiagonalEnriched DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
  (α : Morphism φ A L) {M₀ M₁ J : ModuleR L.source}
  (i : Natural M₀ M₁) (U : Resolution (α.res J))

theorem actualDerived_before_apply (m : ℤ) (z : (maps M₁ J).X m) :
    (before (α.resNat i) U.J).app m ((α.derived M₁ U).app m z) =
      (α.derived M₀ U).app m ((before i J).app m z) := by
  apply graded_ext
  intro X q t e y
  cases X
  calc
    _ = ((α.derived M₁ U).app m z).val () q t ⟨e⟩ ((i.atObj ()).app q y) :=
      before_apply (α.resNat i) U.J m ((α.derived M₁ U).app m z) () e y
    _ = (U.unit.atObj ()).app t (z.val () q t ⟨e⟩ ((i.atObj ()).app q y)) :=
      α.actualDerived_fixed_eval M₁ U m z e ((i.atObj ()).app q y)
    _ = (U.unit.atObj ()).app t (((before i J).app m z).val () q t ⟨e⟩ y) :=
      congrArg ((U.unit.atObj ()).app t) (before_apply i J m z () e y).symm
    _ = _ := (α.actualDerived_fixed_eval M₀ U m ((before i J).app m z) e y).symm

theorem actualDerived_before_onH (m : ℤ) (z : H (maps M₁ J) m) :
    onH (before (α.resNat i) U.J) m
      (onH (α.derived M₁ U) m (reduceH φ (maps M₁ J) m z)) =
    onH (α.derived M₀ U) m
      (reduceH φ (maps M₀ J) m (onH (before i J) m z)) := by
  obtain ⟨z,rfl⟩ := (exacts (maps M₁ J) m).mkQ_surjective z
  simp only [reduceH_cls,onH_cls]
  apply congrArg (cls (maps (α.res M₀) U.J) m)
  exact Subtype.ext (α.actualDerived_before_apply i U m z.val)

#print axioms actualDerived_before_apply
#print axioms actualDerived_before_onH
end HigherReconstruction.DiagonalDGA.Morphism
