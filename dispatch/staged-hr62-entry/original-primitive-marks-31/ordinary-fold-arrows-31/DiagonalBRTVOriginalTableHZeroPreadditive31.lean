import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalClassProduct
import Mathlib.CategoryTheory.Preadditive.Basic

/-! Preadditivity of the original table's already chosen H⁰
category, proved by the actual linear pre/post chain maps. The
structure is opt-in, not an overlapping global instance. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (exacts onH)
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

def originalHZeroPreadditive31 : Preadditive (OriginalHZeroObj31 L) where
  homGroup X Y := (inferInstance : AddCommGroup (L.Hom X.val Y.val 0))
  add_comp X Y Z f g h := by
    change L.comp (zero_add (0:ℤ)) h (f+g) =
      L.comp (zero_add (0:ℤ)) h f + L.comp (zero_add (0:ℤ)) h g
    obtain ⟨z,rfl⟩ := (exacts (L.hom Y.val Z.val) 0).mkQ_surjective h
    calc
      _ = onH (post X.val z) 0 (f+g) := (postH z _).symm
      _ = onH (post X.val z) 0 f + onH (post X.val z) 0 g := map_add _ _ _
      _ = _ := by rw [postH,postH]
  comp_add X Y Z f g h := by
    change L.comp (zero_add (0:ℤ)) (g+h) f =
      L.comp (zero_add (0:ℤ)) g f + L.comp (zero_add (0:ℤ)) h f
    obtain ⟨z,rfl⟩ := (exacts (L.hom X.val Y.val) 0).mkQ_surjective f
    calc
      _ = onH (pre Z.val z) 0 (g+h) := (preH z _).symm
      _ = onH (pre Z.val z) 0 g + onH (pre Z.val z) 0 h := map_add _ _ _
      _ = _ := by rw [preH,preH]

#print axioms originalHZeroPreadditive31
end HigherReconstruction.PointRecovery.Morita.Table
end
