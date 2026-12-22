import HigherReconstruction.DiagonalDGADerived
import HigherReconstruction.DiagonalInjectiveInverse

/-! The actual derived restriction at the fixed object is restriction
of that cochain followed by the indicated resolution map. These are
component reads of the existing chains, with unchanged degree. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched

open DiagonalRight DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {M N P : ModuleR Q}

theorem actualPostLinear_eval (j : Natural N P) (m : ℤ) (z : (maps M N).X m)
    (X : Q.Obj) {q t : ℤ} (e : m+q=t) (y : (M.c X).X q) :
    ((postLinear M j).app m z).val X q t ⟨e⟩ y =
      (j.atObj X).app t (z.val X q t ⟨e⟩ y) := by
  calc
    _ = (closedMap j).val X t t ⟨zero_add t⟩ (z.val X q t ⟨e⟩ y) := by
      rw [postLinear_eq,times_at _ _ _ _ e e]
    _ = _ := rfl

#print axioms actualPostLinear_eval
end HigherReconstruction.DiagonalEnriched

namespace HigherReconstruction.DiagonalDGA.Morphism
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}

theorem actualDerived_fixed_eval (α : Morphism φ A L) (M : ModuleR L.source)
    {J : ModuleR L.source} (U : Resolution (α.res J)) (m : ℤ)
    (z : (maps M J).X m) {q t : ℤ} (e : m+q=t) (y : ((α.res M).c ()).X q) :
    ((α.derived M U).app m z).val () q t ⟨e⟩ y =
      (U.unit.atObj ()).app t (z.val () q t ⟨e⟩ y) := by
  calc
    _ = (closedMap U.unit).val () t t ⟨zero_add t⟩
        (((α.resMaps M J).app m z).val () q t ⟨e⟩ y) := by
      rw [derived_apply,times_at _ _ _ _ e e]
    _ = _ := rfl

#print axioms actualDerived_fixed_eval
end HigherReconstruction.DiagonalDGA.Morphism
