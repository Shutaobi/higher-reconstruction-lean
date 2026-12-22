import HigherReconstruction.PeifferActualNodeBoothCutStalk31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! The two literal right-column stalks and their actual split maps.
The regular stalk is (Λ)e; the summand stalk is (eΛ)e. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk DiagonalTower CategoryTheory FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRegularColumnCoh31 : Coh (ground k).R :=
  StalkBounded.boothCohOfSubmodule31
    ((C (ground k).R (ground k).G).cutE (ActualNodeBoothRightRegular31 k))
    (FiniteQuotient.ExactImage.finiteColumn (ground k).R (ground k).G)

def actualNodeBoothRegularColumnStalk31 : BoundedCoh (ground k).R :=
  StalkBounded.object (actualNodeBoothRegularColumnCoh31 k)

theorem actualNodeBoothCutSplit_pi31 :
    (actualNodeBoothRightECutProj31 k).comp (actualNodeBoothRightECutIncl31 k) =
      (LinearMap.id : ActualNodeBoothRightECut31 k →ₗ[(ground k).R] ActualNodeBoothRightECut31 k) :=
  LinearMap.ext (actualNodeBoothRightECut_proj_incl31 k)

theorem actualNodeBoothCutSplit_ip31 :
    (actualNodeBoothRightECutIncl31 k).comp (actualNodeBoothRightECutProj31 k) =
      actualNodeBoothCutRegular31 k ((C (ground k).R (ground k).G).data k).e := by
  apply LinearMap.ext
  intro x
  exact (actualNodeBoothRightECut_incl_proj31 k x).trans
    (LinearMap.congr_fun (actualNodeBoothCutRegular_dataE31 k) x).symm

def actualNodeBoothCutStalkIncl31 :
    Chain (actualNodeBoothRightECutStalk31 k).cochain (actualNodeBoothRegularColumnStalk31 k).cochain :=
  StalkComplex.morphism (M:=actualNodeBoothRightECutCoh31 k)
    (N:=actualNodeBoothRegularColumnCoh31 k) (actualNodeBoothRightECutIncl31 k)

def actualNodeBoothCutStalkProj31 :
    Chain (actualNodeBoothRegularColumnStalk31 k).cochain (actualNodeBoothRightECutStalk31 k).cochain :=
  StalkComplex.morphism (M:=actualNodeBoothRegularColumnCoh31 k)
    (N:=actualNodeBoothRightECutCoh31 k) (actualNodeBoothRightECutProj31 k)

def actualNodeBoothCutStalkIdem31 :
    Chain (actualNodeBoothRegularColumnStalk31 k).cochain (actualNodeBoothRegularColumnStalk31 k).cochain :=
  StalkComplex.morphism (M:=actualNodeBoothRegularColumnCoh31 k)
    (N:=actualNodeBoothRegularColumnCoh31 k)
    (actualNodeBoothCutRegular31 k ((C (ground k).R (ground k).G).data k).e)

theorem actualNodeBoothCutStalk_pi31 :
    Chain.comp (actualNodeBoothCutStalkProj31 k) (actualNodeBoothCutStalkIncl31 k) =
      Chain.id (actualNodeBoothRightECutStalk31 k).cochain := by
  let F := OriginalCohCat31.stalkFunctor31 (ground k).R
  let X : OriginalCohCat31 (ground k).R := ⟨actualNodeBoothRightECutCoh31 k⟩
  let Y : OriginalCohCat31 (ground k).R := ⟨actualNodeBoothRegularColumnCoh31 k⟩
  let i : X ⟶ Y := actualNodeBoothRightECutIncl31 k
  let p : Y ⟶ X := actualNodeBoothRightECutProj31 k
  have h : i ≫ p = 𝟙 X := actualNodeBoothCutSplit_pi31 k
  exact ((F.map_comp i p).symm.trans (congrArg F.map h)).trans (F.map_id X)

theorem actualNodeBoothCutStalk_ip31 :
    Chain.comp (actualNodeBoothCutStalkIncl31 k) (actualNodeBoothCutStalkProj31 k) =
      actualNodeBoothCutStalkIdem31 k := by
  let F := OriginalCohCat31.stalkFunctor31 (ground k).R
  let X : OriginalCohCat31 (ground k).R := ⟨actualNodeBoothRightECutCoh31 k⟩
  let Y : OriginalCohCat31 (ground k).R := ⟨actualNodeBoothRegularColumnCoh31 k⟩
  let i : X ⟶ Y := actualNodeBoothRightECutIncl31 k
  let p : Y ⟶ X := actualNodeBoothRightECutProj31 k
  let e : Y ⟶ Y := actualNodeBoothCutRegular31 k ((C (ground k).R (ground k).G).data k).e
  have h : p ≫ i = e := actualNodeBoothCutSplit_ip31 k
  exact (F.map_comp p i).symm.trans (congrArg F.map h)

#print axioms actualNodeBoothCutStalk_pi31
#print axioms actualNodeBoothCutStalk_ip31
end HigherReconstruction.ResidueDual.Node
