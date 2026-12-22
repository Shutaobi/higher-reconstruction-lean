import HigherReconstruction.DiagonalBRTVEPCoherentRepresentativeLift31

/-! The original ordinary coherent source, closed literal
representatives, their true cohomology classes and induced coker
maps. Only this structure is instantiated concretely; dependent
naturality is proved by the generic lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
open DiagonalClasses (pick cls_pick)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

private abbrev epDirectCohRepLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => epDirectCohRepLiteralTable31 k F

def epDirectCokerCoherentData31 :
    epCoherentRepresentativeData31 (actualSYCoherentProjectionFunctor31 k (R:=R))
      (actualSYReferenceLiteralCokerFunctor31 k s a) where
  coh X := typedLiteralCokerCoherent31 k s X.val
  reps X Y := (ℒ).ZMap X.val Y.val 0
  cls x := Table.degreeZero x
  choose {X Y} f := pick ((ℒ).hom X.val Y.val) 0 f
  cls_choose f := cls_pick f
  ordinary x := typedLiteralCoherentCokerMap31 k s x
  objEq _ := rfl
  arrowEq x := by
    have h₁ := typedLiteralSYCokerMap_read31 k s a x
    have h₂ := actualSYReferenceLiteralCokerHom_cls31 k s a x
    have h₃ := actualSYReferenceLiteralCokerFunctor_read31 k s a x
    exact ((heq_of_eq h₁.symm).trans (heq_of_eq h₂)).trans (heq_of_eq h₃.symm)

#print axioms epDirectCokerCoherentData31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
