import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYLiftArrow31
import Mathlib.Logic.Small.Defs

/-! Size of an actual cohomology grade transfers through the true
quasi of its chain map. In the first lemma the target is a literal
Hom raise; no carrier resizing is granted to the ambient source. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower DiagonalRight
open DiagonalClasses (H)
universe u v
variable {k : Type u} [Field k]

theorem smallGrade_of_actualHomLiftQuasi31 (A : Cochain.{u,u+1} k) (B : Cochain.{u,u} k)
    (f : Chain A (liftCochain B)) (hf : Quasi f) (n : ℤ) : Small.{u} (H A n) :=
  Small.mk' (((DiagonalClasses.iso f hf n).trans (liftHGradeEquiv31 B n).symm).toEquiv)

theorem smallGrade_to_actualQuasi31 {A B : Cochain.{u,v} k} (f : Chain A B)
    (hf : Quasi f) (n : ℤ) [Small.{u} (H A n)] : Small.{u} (H B n) :=
  small_map (DiagonalClasses.iso f hf n).symm.toEquiv

#print axioms smallGrade_of_actualHomLiftQuasi31
#print axioms smallGrade_to_actualQuasi31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
