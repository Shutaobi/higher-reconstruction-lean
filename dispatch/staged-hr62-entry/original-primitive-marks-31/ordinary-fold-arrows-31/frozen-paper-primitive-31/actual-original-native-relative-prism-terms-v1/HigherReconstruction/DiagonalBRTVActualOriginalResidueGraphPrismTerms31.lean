import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphPrismValues31
import HigherReconstruction.DiagonalGraphWalkFormClassify31

/-! An actual degree −1 native coefficient on every original
graph word. The classifier's equality is used only to regrade
the exact word, and the legal entries use the original anchor
sums. No differential or multilinearity claim is substituted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "D" => S.supported.dg

def originalResidueGraphPrismOnForm31 (f : TermsAt (G) r)
    {x y : Unit ⊕ S.supported.Obj} (W : Table.Graph.WalkForm31 (F) x y) :
    (Table.Graph.WalkForm31.read31 (F) W).deg+(r-1)=n → ((G).hom x y).X n := by
  cases W with
  | @pureLeft x y V =>
    cases x; cases y
    exact originalResidueGraphPrismPureLeft31 S f V
  | pureRight => exact fun _ => 0
  | @mixed x b s y p V c U =>
    cases s; cases y
    exact originalResidueGraphPrismMixed31 S f (p:=p) V c U
  | forbidden => exact fun _ => 0

def originalResidueGraphPrismTerms31 (f : TermsAt (G) r) :
    TermsAt (G) (r-1) :=
  fun {x y n} W h =>
    let a := Table.Graph.classifyWalkForm31 (F) W
    originalResidueGraphPrismOnForm31 S f a.val
      ((congrArg (fun w : Table.Walk (G) x y => w.deg+(r-1)) a.property).trans h)

#print axioms originalResidueGraphPrismOnForm31
#print axioms originalResidueGraphPrismTerms31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
