import HigherReconstruction.DiagonalDGARestrict
import HigherReconstruction.DiagonalClassProduct

/-!
# Exact form of the external change-of-dg-algebras theorem

For a unital quasi-isomorphism of dg algebras, restriction induces a
fully faithful functor of derived module categories. Here its effect
on RHom is written explicitly with K-injective targets. The base ring
change is along k → R. The only input concerns ordinary dg algebras;
it makes no reference to completions, exterior operators, Δ or HH.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

def post {Q : Source.{u,w,0} k} (M : ModuleR Q) {N P : ModuleR Q} (η : Natural N P) :
    Chain (maps M N) (maps M P) where
  app n := {
    toFun f := times (zero_add n) (closedMap η) f
    map_add' f g := times_add _ _ _ _
    map_smul' c f := by
      apply graded_ext
      intro X q s e x
      exact map_smul ((closedMap η).val X (n+q) s ⟨by omega⟩) c _ }
  comm n f := by
    change (maps M P).d n (times (zero_add n) (closedMap η) f) =
        times (zero_add (n+1)) (closedMap η) ((maps M N).d n f)
    rw [times_d,closed_d,zero_times,zero_add]
    exact if_pos rfl

def derived (M : ModuleR L.source) {J : ModuleR L.source} (U : Resolution (α.res J)) :
    Chain (DiagonalTensor.forget φ (maps M J)) (maps (α.res M) U.J) :=
  (post _ U.unit).comp (α.resMaps M J)

theorem derived_apply (M : ModuleR L.source) {J : ModuleR L.source} (U : Resolution (α.res J))
    (n : ℤ) (x : (maps M J).X n) :
    (α.derived M U).app n x =
    times (zero_add n) (closedMap U.unit) ((α.resMaps M J).app n x) := rfl

def resolved {M : ModuleR L.source} (J : Resolution M) (U : Resolution (α.res J.J)) :
    Resolution (α.res M) where
  J := U.J
  unit := U.unit.comp (α.resNat J.unit)
  iso X := (U.iso X).comp (α.res_quasi J.iso X)
  localizes := U.localizes

end Morphism

def RHomRestriction (φ : k →+* R) : Prop :=
  ∀ {A : Algebra.{u,w} k} {L : Algebra.{v,w} R} (α : Morphism φ A L),
    Quasi α.f → ∀ M J : ModuleR L.source, KInjective J →
      ∀ U : Resolution (α.res J), Quasi (α.derived M U)

#print axioms Morphism.derived
#print axioms Morphism.resolved
#print axioms RHomRestriction
end
end HigherReconstruction.DiagonalDGA
