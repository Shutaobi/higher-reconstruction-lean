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
open DiagonalClasses (onH pick cls_pick)
universe u v w
variable {k : Type u} [Field k] {O : Type w} (L : Table.{u,v,w} k O)
variable {A B C : O}

private def postOriginalHZeroLinear31 (g : L.Hom B C 0) :
    L.Hom A B 0 →ₗ[k] L.Hom A C 0 :=
  onH (post (L:=L) A (pick (L.hom B C) 0 g)) 0

private theorem postOriginalHZeroLinear_apply31 (g : L.Hom B C 0) (x : L.Hom A B 0) :
    postOriginalHZeroLinear31 L (A:=A) g x = L.comp (zero_add (0:ℤ)) g x := by
  let z := pick (L.hom B C) 0 g
  change onH (post (L:=L) A z) 0 x = _
  exact (postH (L:=L) (W:=A) z x).trans
    (congrArg (fun y => L.comp (zero_add (0:ℤ)) y x) (cls_pick g))

private def preOriginalHZeroLinear31 (f : L.Hom A B 0) :
    L.Hom B C 0 →ₗ[k] L.Hom A C 0 :=
  onH (pre (L:=L) C (pick (L.hom A B) 0 f)) 0

private theorem preOriginalHZeroLinear_apply31 (f : L.Hom A B 0) (x : L.Hom B C 0) :
    preOriginalHZeroLinear31 L (C:=C) f x = L.comp (zero_add (0:ℤ)) x f := by
  let z := pick (L.hom A B) 0 f
  change onH (pre (L:=L) C z) 0 x = _
  exact (preH (L:=L) (W:=C) z x).trans
    (congrArg (fun y => L.comp (zero_add (0:ℤ)) x y) (cls_pick f))

instance originalHZeroPreadditive31 : Preadditive (OriginalHZeroObj31 L) where
  homGroup A B := inferInstanceAs (AddCommGroup (L.Hom A.val B.val 0))
  add_comp A B C f g h := by
    let x : L.Hom A.val B.val 0 := f
    let y : L.Hom A.val B.val 0 := g
    simpa only [postOriginalHZeroLinear_apply31] using
      (postOriginalHZeroLinear31 L (A:=A.val) (B:=B.val) (C:=C.val) h).map_add x y
  comp_add A B C f g h := by
    let x : L.Hom B.val C.val 0 := g
    let y : L.Hom B.val C.val 0 := h
    simpa only [preOriginalHZeroLinear_apply31] using
      (preOriginalHZeroLinear31 L (A:=A.val) (B:=B.val) (C:=C.val) f).map_add x y

instance originalHZeroLinear31 : CategoryTheory.Linear k (OriginalHZeroObj31 L) where
  homModule A B := inferInstanceAs (Module k (L.Hom A.val B.val 0))
  smul_comp A B C a f g := by
    let x : L.Hom A.val B.val 0 := f
    simpa only [postOriginalHZeroLinear_apply31] using
      (postOriginalHZeroLinear31 L (A:=A.val) (B:=B.val) (C:=C.val) g).map_smul a x
  comp_smul A B C f a g := by
    let x : L.Hom B.val C.val 0 := g
    simpa only [preOriginalHZeroLinear_apply31] using
      (preOriginalHZeroLinear31 L (A:=A.val) (B:=B.val) (C:=C.val) f).map_smul a x

#print axioms originalHZeroPreadditive31
#print axioms originalHZeroLinear31
end HigherReconstruction.PointRecovery.Morita.Table
end
