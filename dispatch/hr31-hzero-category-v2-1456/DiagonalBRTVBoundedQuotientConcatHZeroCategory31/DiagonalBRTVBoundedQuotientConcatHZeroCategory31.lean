import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatHZero31
import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatWordUnit31
import Mathlib.CategoryTheory.Functor.Basic

/-! The degree-zero category of the actual word complex and the ordinary
coherent-module functor. No faithfulness or localization claim is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def wordHZeroIdentity31 (A : BoundedCoh R) : WordHZero31 k K A A :=
  wordHZeroClass31 k K A A (wordZeroCycle31 k K (idHom A) (idHom_closed A))

theorem wordHZeroComp31_id_left (x : WordHZero31 k K A B) :
    wordHZeroComp31 k K A B B (wordHZeroIdentity31 k K B) x = x := by
  obtain ⟨y,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
  change wordHZeroComp31 k K A B B (wordHZeroClass31 k K B B (wordZeroCycle31 k K (idHom B) (idHom_closed B)))
    (wordHZeroClass31 k K A B y) = wordHZeroClass31 k K A B y
  rw [wordHZeroComp31_class]
  apply congrArg (wordHZeroClass31 k K A B)
  apply Subtype.ext
  exact concatWord31_id_left k K (A:=A) (B:=B) 0 y.val

theorem wordHZeroComp31_id_right (y : WordHZero31 k K A B) :
    wordHZeroComp31 k K A A B y (wordHZeroIdentity31 k K A) = y := by
  obtain ⟨x,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective y
  change wordHZeroComp31 k K A A B (wordHZeroClass31 k K A B x)
      (wordHZeroClass31 k K A A (wordZeroCycle31 k K (idHom A) (idHom_closed A))) =
    wordHZeroClass31 k K A B x
  rw [wordHZeroComp31_class]
  apply congrArg (wordHZeroClass31 k K A B)
  apply Subtype.ext
  exact concatWord31_id_right k K (A:=A) (B:=B) 0 x.val

open SYStalk.StalkBounded in
private theorem wordHZeroOrdinaryIdVal31 (M : Coh R) :
    (ordinary (LinearMap.id : M.M →ₗ[R] M.M)).val = idHom (object M) := by
  funext i
  by_cases h : i = 0
  · subst i
    rfl
  · apply LinearMap.ext
    intro x
    letI : Subsingleton ((object M).cochain.X i) := SYStalk.StalkComplex.nonzero_degree_trivial M i h
    rw [Subsingleton.elim x 0]
    simp only [map_zero]

open SYStalk.StalkBounded in
theorem wordHZeroOrdinary31_id (M : Coh R) :
    wordHZeroOrdinary31 k K (LinearMap.id : M.M →ₗ[R] M.M) =
      wordHZeroIdentity31 k K (object M) := by
  unfold wordHZeroOrdinary31 wordHZeroIdentity31
  apply congrArg (wordHZeroClass31 k K (object M) (object M))
  apply Subtype.ext
  exact congrArg (zeroWord k K) (wordHZeroOrdinaryIdVal31 M)

structure WordHZeroObj31 (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (K : BoundedCoh R → Prop) where
  model : BoundedCoh R

instance wordHZeroCategory31 : Category (WordHZeroObj31 k K) where
  Hom X Y := WordHZero31 k K X.model Y.model
  id X := wordHZeroIdentity31 k K X.model
  comp {X Y Z} f g := wordHZeroComp31 k K X.model Y.model Z.model g f
  id_comp := by
    intro X Y f
    exact wordHZeroComp31_id_right k K (A:=X.model) (B:=Y.model) f
  comp_id := by
    intro X Y f
    exact wordHZeroComp31_id_left k K (A:=X.model) (B:=Y.model) f
  assoc := by
    intro W X Y Z f g h
    exact (wordHZeroComp31_assoc k K (A:=W.model) (B:=X.model) (C:=Y.model) (D:=Z.model) h g f).symm

structure WordOrdinaryCohObj31 (R : Type u) [CommRing R] where
  moduleObj : Coh R

instance wordOrdinaryCohCategory31 : Category (WordOrdinaryCohObj31 R) where
  Hom X Y := X.moduleObj.M →ₗ[R] Y.moduleObj.M
  id X := LinearMap.id
  comp f g := g.comp f
  id_comp := by intro X Y f; exact LinearMap.comp_id f
  comp_id := by intro X Y f; exact LinearMap.id_comp f
  assoc := by
    intro W X Y Z f g h
    let F : W.moduleObj.M →ₗ[R] X.moduleObj.M := f
    let G : X.moduleObj.M →ₗ[R] Y.moduleObj.M := g
    let H : Y.moduleObj.M →ₗ[R] Z.moduleObj.M := h
    change H.comp (G.comp F) = (H.comp G).comp F
    exact LinearMap.ext (fun _ => rfl)

def wordHZeroOrdinaryFunctor31 : WordOrdinaryCohObj31 R ⥤ WordHZeroObj31 k K where
  obj X := ⟨SYStalk.StalkBounded.object X.moduleObj⟩
  map {X Y} f := wordHZeroOrdinary31 k K (M:=X.moduleObj) (N:=Y.moduleObj) f
  map_id X := wordHZeroOrdinary31_id k K X.moduleObj
  map_comp {X Y Z} f g :=
    (wordHZeroOrdinary31_comp k K (M:=X.moduleObj) (N:=Y.moduleObj) (T:=Z.moduleObj) f g).symm

#print axioms wordHZeroIdentity31
#print axioms wordHZeroComp31_id_left
#print axioms wordHZeroComp31_id_right
#print axioms wordHZeroOrdinary31_id
#print axioms wordHZeroCategory31
#print axioms wordOrdinaryCohCategory31
#print axioms wordHZeroOrdinaryFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
