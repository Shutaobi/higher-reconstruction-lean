import HigherReconstruction.LYNamed
import HigherReconstruction.BarMarked

/-! The actual tensor homotopy input to LH 1.4.2 on the original
selected mixed quiver, in the suspension of LH 1.2.2. The native
identity is d h + h d = 1 - i p, so for b1 = -d the suspended
homotopy h has [b1,h] = i p - 1. This file gives the all-word
relative coproduct with the same h in its cogenerator, not the
perturbed transfer or its unit theorem. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
  (S : ShiftRows D E T) (C : UnitSDR S)

def selectedLHProjectorRows21 : List (Letter S) → Letters k (Letter S)
  | [⟨(i,j),n,a⟩] =>
      encode S i j n (C.inc i j n (C.proj i j n (B S i j n a)))
  | _ => 0

def selectedLHHomotopyRows21 : List (Letter S) → Letters k (Letter S)
  | [⟨(i,j),n,a⟩] =>
      let x : (Ch S i j).X (n-1+1) :=
        (sub_add_cancel n (1 : ℤ)).symm ▸ B S i j n a
      encode S i j (n-1) (C.h i j (n-1) x)
  | _ => 0

def selectedLHBarHomotopy21 : Words k (Letter S) →ₗ[k] Words k (Letter S) :=
  BarMarked.marked (expand (selectedLHProjectorRows21 S C)) (parity (g S))
    (selectedLHHomotopyRows21 S C)

theorem selectedLHBarHomotopy_relative21 :
    Relative (expand (selectedLHProjectorRows21 S C)) (parity (g S))
      (selectedLHBarHomotopy21 S C) :=
  BarMarked.marked_relative
    (expand_is_coalgebra (selectedLHProjectorRows21 S C))
    (BarMarked.parity_coal (k:=k) (g S)) (selectedLHHomotopyRows21 S C)

theorem selectedLHBarHomotopy_core21 :
    corestrict.comp (selectedLHBarHomotopy21 S C) =
      taylor (selectedLHHomotopyRows21 S C) := by
  have eF : expand (selectedLHProjectorRows21 S C) (1 : Words k (Letter S)) = 1 := by
    simpa only [word_nil] using (expand_empty (selectedLHProjectorRows21 S C))
  exact BarMarked.marked_corestrict eF (parity_one (g S))
    (expand_preserves_counit (selectedLHProjectorRows21 S C))
    (BarMarked.parity_counital (k:=k) (g S)) (selectedLHHomotopyRows21 S C)

#print axioms selectedLHBarHomotopy_relative21
#print axioms selectedLHBarHomotopy_core21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
