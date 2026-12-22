import HigherReconstruction.DiagonalBRTVOriginalSplitPairTransport31
import HigherReconstruction.DiagonalBRTVOriginalCohSplitComplement31
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The actual ordinary split complement and its image under an
additive functor, on the original linear maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory PointRecovery.Morita
universe u
variable {R : Type u} [CommRing R]

def originalCohPreadditive31 : Preadditive (OriginalCohCat31 R) where
  homGroup A B := (inferInstance : AddCommGroup (A.coh.M →ₗ[R] B.coh.M))
  add_comp A B C f g h := by
    apply LinearMap.ext
    intro x
    exact h.map_add (f x) (g x)
  comp_add A B C f g h := rfl

attribute [local instance] originalCohPreadditive31
variable {A B : Coh R}

def originalCohActualSplitPair31 (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] A.M)
    (h : p.comp i = LinearMap.id) :
    OriginalSplitPair31 (⟨A⟩ : OriginalCohCat31 R)
      ⟨originalCohSplitComplement31 i p h⟩ ⟨B⟩ where
  i := i
  j := (LinearMap.ker p).subtype
  p := p
  q := originalCohSplitComplementProj31 i p h
  ip := h
  jq := originalCohSplitComplement_retract31 i p h
  iq := originalCohSplitComplement_proj_inc_zero31 i p h
  jp := originalCohSplitComplement_ret_inc_zero31 p
  id_read := originalCohSplitComplement_sum31 i p h

#print axioms originalCohPreadditive31
#print axioms originalCohActualSplitPair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV

namespace HigherReconstruction.PointRecovery.Morita.OriginalSplitPair31
open CategoryTheory
universe u v w z
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type w} [Category.{z} D] [Preadditive D]
variable {A B X : C} (s : OriginalSplitPair31 A B X) (F : C ⥤ D) [F.Additive]

def mapped31 : OriginalSplitPair31 (F.obj A) (F.obj B) (F.obj X) where
  i := F.map s.i
  j := F.map s.j
  p := F.map s.p
  q := F.map s.q
  ip := by rw [← F.map_comp,s.ip,F.map_id]
  jq := by rw [← F.map_comp,s.jq,F.map_id]
  iq := by rw [← F.map_comp,s.iq,F.map_zero]
  jp := by rw [← F.map_comp,s.jp,F.map_zero]
  id_read := by rw [← F.map_comp,← F.map_comp,← F.map_add,s.id_read,F.map_id]

#print axioms mapped31
end HigherReconstruction.PointRecovery.Morita.OriginalSplitPair31
end
