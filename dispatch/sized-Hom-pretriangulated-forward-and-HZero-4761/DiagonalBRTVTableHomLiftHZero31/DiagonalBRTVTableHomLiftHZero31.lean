import HigherReconstruction.DiagonalBRTVTableHomLiftGradedOps31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Use the already verified all-degree quotient-class lift to
give the two literal identity-on-labels H⁰ functors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
open DiagonalClasses (cls)
universe u v w
variable {k : Type u} [Field k] {O : Type w}
variable (T : Table.{u,v,w} k O)

def liftHZeroEquiv31 (A B : O) : T.Hom A B 0 ≃ₗ[k] (liftTable T).Hom A B 0 :=
  liftHGradeEquiv31 (T.hom A B) 0

theorem liftHZeroEquiv31_cls {A B : O} (x : T.ZMap A B 0) :
    liftHZeroEquiv31 T A B (cls (T.hom A B) 0 x) =
      cls ((liftTable T).hom A B) 0 (upCycleGrade31 (T.hom A B) 0 x) :=
  liftHGradeEquiv31_cls (T.hom A B) 0 x

theorem liftHZeroEquiv31_comp {A B C : O} (y : T.Hom B C 0) (x : T.Hom A B 0) :
    liftHZeroEquiv31 T A C (T.comp (zero_add (0:ℤ)) y x) =
      (liftTable T).comp (zero_add (0:ℤ)) (liftHZeroEquiv31 T B C y) (liftHZeroEquiv31 T A B x) :=
  liftHGrade_comp31 T (zero_add (0:ℤ)) y x

def liftTableHZeroUp31 : Table.OriginalHZeroObj31 T ⥤ Table.OriginalHZeroObj31 (liftTable T) where
  obj A := ⟨A.val⟩
  map {A B} f := liftHZeroEquiv31 T A.val B.val f
  map_id A := liftHGrade_ident31 T A.val
  map_comp f g := liftHZeroEquiv31_comp T g f

def liftTableHZeroDown31 : Table.OriginalHZeroObj31 (liftTable T) ⥤ Table.OriginalHZeroObj31 T where
  obj A := ⟨A.val⟩
  map {A B} f := (liftHZeroEquiv31 T A.val B.val).symm f
  map_id A := by
    apply (liftHZeroEquiv31 T A.val A.val).injective
    change liftHZeroEquiv31 T A.val A.val ((liftHZeroEquiv31 T A.val A.val).symm ((liftTable T).ident A.val)) =
      liftHZeroEquiv31 T A.val A.val (T.ident A.val)
    rw [LinearEquiv.apply_symm_apply]
    exact (liftHGrade_ident31 T A.val).symm
  map_comp {A B C} f g := by
    apply (liftHZeroEquiv31 T A.val C.val).injective
    change liftHZeroEquiv31 T A.val C.val ((liftHZeroEquiv31 T A.val C.val).symm
      ((liftTable T).comp (zero_add (0:ℤ)) g f)) =
        liftHZeroEquiv31 T A.val C.val (T.comp (zero_add (0:ℤ))
          ((liftHZeroEquiv31 T B.val C.val).symm g) ((liftHZeroEquiv31 T A.val B.val).symm f))
    rw [LinearEquiv.apply_symm_apply, liftHZeroEquiv31_comp,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

#print axioms liftHZeroEquiv31
#print axioms liftHZeroEquiv31_cls
#print axioms liftHZeroEquiv31_comp
#print axioms liftTableHZeroUp31
#print axioms liftTableHZeroDown31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
