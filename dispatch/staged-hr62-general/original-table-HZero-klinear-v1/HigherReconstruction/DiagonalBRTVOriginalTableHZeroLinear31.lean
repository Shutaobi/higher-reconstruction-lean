import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalEnhancementAction
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! The original Table H⁰ category has the existing cohomology
linear structures on Hom, with bilinearity proved by the actual
pre/post chain maps. This neither chooses new Hom representatives
nor makes the original category a different model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (exacts onH)
universe u v w
variable {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
variable {A B C : O}

private theorem postOriginalHZero31 (z : L.ZMap B C 0) (x : L.Hom A B 0) :
    onH (post (L:=L) A z) 0 x = L.comp (zero_add (0:ℤ)) (degreeZero z) x :=
  postH (L:=L) (W:=A) z x

private theorem preOriginalHZero31 (z : L.ZMap A B 0) (x : L.Hom B C 0) :
    onH (pre (L:=L) C z) 0 x = L.comp (zero_add (0:ℤ)) x (degreeZero z) :=
  preH (L:=L) (W:=C) z x

instance originalHZeroPreadditive31 : Preadditive (OriginalHZeroObj31 L) where
  homGroup A B := inferInstanceAs (AddCommGroup (L.Hom A.val B.val 0))
  add_comp A B C f g h := by
    obtain ⟨z,rfl⟩ := (exacts (L.hom B.val C.val) 0).mkQ_surjective h
    have e := map_add (onH (post (L:=L) A.val z) 0) f g
    rw [postOriginalHZero31 L, postOriginalHZero31 L, postOriginalHZero31 L] at e
    exact e
  comp_add A B C f g h := by
    obtain ⟨z,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
    have e := map_add (onH (pre (L:=L) C.val z) 0) g h
    rw [preOriginalHZero31 L, preOriginalHZero31 L, preOriginalHZero31 L] at e
    exact e

instance originalHZeroLinear31 : CategoryTheory.Linear k (OriginalHZeroObj31 L) where
  homModule A B := inferInstanceAs (Module k (L.Hom A.val B.val 0))
  smul_comp A B C a f g := by
    obtain ⟨z,rfl⟩ := (exacts (L.hom B.val C.val) 0).mkQ_surjective g
    have e := map_smul (onH (post (L:=L) A.val z) 0) a f
    rw [postOriginalHZero31 L, postOriginalHZero31 L] at e
    exact e
  comp_smul A B C f a g := by
    obtain ⟨z,rfl⟩ := (exacts (L.hom A.val B.val) 0).mkQ_surjective f
    have e := map_smul (onH (pre (L:=L) C.val z) 0) a g
    rw [preOriginalHZero31 L, preOriginalHZero31 L] at e
    exact e

#print axioms originalHZeroPreadditive31
#print axioms originalHZeroLinear31
end HigherReconstruction.PointRecovery.Morita.Table
end
