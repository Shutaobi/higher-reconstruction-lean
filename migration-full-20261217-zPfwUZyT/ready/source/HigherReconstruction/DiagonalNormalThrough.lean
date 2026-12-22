import HigherReconstruction.DiagonalNormalPull
import HigherReconstruction.DiagonalCohomology
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.DiagonalTower HigherReconstruction.DiagonalClasses
namespace Complex
variable {C T : Complex P} {N : Bimodule P Y}

def total (C : Complex P) (N : Bimodule P Y) : Cochain k where
  X := C.Co N
  d d := C.differential N (rfl : d+1=d+1)
  dd _ f := square rfl rfl f

def Arrow.asChain (a : Arrow C T) (N : Bimodule P Y) : Chain (T.total N) (C.total N) where
  app := a.pull N
  comm _ f := a.pull_diff rfl f

theorem Arrow.liftClosed (a : Arrow C T) (f : C.Co N (d+1))
    (hf : C.differential N (rfl : d+1+1=d+1+1) f = 0) :
    ∃ g : T.Co N (d+1), T.differential N (rfl : d+1+1=d+1+1) g = 0 ∧
      ∃ w : C.Co N d, a.pull N (d+1) g + C.differential N rfl w = f := by
  have h := a.inverse.left.closed_eq (rfl : d+1=d+1) rfl hf
  change a.pull N _ (a.inverse.back.pull N _ f) - f = _ at h
  refine ⟨a.inverse.back.pull N _ f,?_, -(a.inverse.left.dual N (rfl : d+1=d+1) f),?_⟩
  · rw [Arrow.pull_diff,hf,map_zero]
  · rw [map_neg,← h]
    abel

theorem Arrow.detectClosed (a : Arrow C T) (f : T.Co N (d+1))
    (hf : T.differential N (rfl : d+1+1=d+1+1) f = 0)
    (b : ∃ w : C.Co N d, C.differential N rfl w = a.pull N _ f) :
    ∃ z : T.Co N d, T.differential N rfl z = f := by
  obtain ⟨w,hw⟩ := b
  have h := a.inverse.right.closed_eq (rfl : d+1=d+1) rfl hf
  change a.inverse.back.pull N _ (a.pull N _ f) - f = _ at h
  refine ⟨a.inverse.back.pull N _ w - a.inverse.right.dual N (rfl : d+1=d+1) f,?_⟩
  rw [map_sub,Arrow.pull_diff,hw,← h]
  abel

theorem Arrow.pull_quasi (a : Arrow C T) (N : Bimodule P Y) : Quasi (a.asChain N) where
  lift _ := a.liftClosed
  detect _ := a.detectClosed

def Arrow.restrictH (a : Arrow C T) (N : Bimodule P Y) (d : ℤ) :
    H (T.total N) d ≃ₗ[k] H (C.total N) d :=
  iso _ (a.pull_quasi N) d

theorem Arrow.restrictH_cls (a : Arrow C T) (x : cycles (T.total N) d) :
    a.restrictH N d (cls (T.total N) d x) = cls (C.total N) d (onCycles (a.asChain N) d x) := rfl

#print axioms total
#print axioms Arrow.asChain
#print axioms Arrow.pull_quasi
#print axioms Arrow.restrictH
#print axioms Arrow.restrictH_cls
end Complex
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
