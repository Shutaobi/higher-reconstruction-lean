import HigherReconstruction.OddRoofCFMatch
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 

namespace Control
open HigherReconstruction.FormalSeriesPartial


def constant (I : Type) (r : ℤ) : Key I := ⟨∅,r,0⟩
def label (c : Option I) (r : ℤ) : Key I := ⟨{c},r,0⟩
def vector (i : I) : Key I := ⟨∅,0,bump i⟩

omit [Fintype I] in
theorem ordinary_zero (k : Type) [Field k] (o : Labels I) (s : Finset (Option I))
    (r : ℤ) :
    ordinary k o ⟨s,r,0⟩ = blade s (up k I (r+eta s)) := by
  rw [ordinary_eq,atom_rebase,atom_blade]
  have e : MvPowerSeries.monomial (0:I →₀ ℕ) (1:k) = 1 := by
    apply MvPowerSeries.ext
    intro m
    simp [MvPowerSeries.coeff_one]
  dsimp only [rise]
  rw [e,up]

omit [Fintype I] in
theorem at_constant (k : Type) [Field k] (o : Labels I) (r : ℤ) :
    ordinary k o (constant I r) = blade ∅ (up k I r) := by
  rw [constant,ordinary_zero]
  simp [Weight.eta]

omit [Fintype I] in
theorem at_eta (k : Type) [Field k] (o : Labels I) (r : ℤ) :
    ordinary k o (label none r) = blade {none} (up k I (r+1)) := by
  rw [label,ordinary_zero]
  simp [Weight.eta]

omit [Fintype I] in
theorem at_theta (k : Type) [Field k] (o : Labels I) (i : I) :
    ordinary k o (label (some i) 0) = blade {some i} 1 := by
  rw [label,ordinary_zero]
  simp [Weight.eta,up_zero]

omit [Fintype I] in
theorem at_vector (k : Type) [Field k] (o : Labels I) (i : I) :
    ordinary k o (vector i) = blade ∅ (mon 0 (MvPowerSeries.monomial (bump i) (1:k))) := by
  rw [ordinary_eq,atom_rebase,atom_blade,vector]
  simp [rise,Weight.eta]

omit [Fintype I] in
theorem contract_one (o : Labels I) (c : Option I) (x : La k I) :
    contractL o c (blade {c} x) = blade ∅ x := by
  have h := Weight.inserted o (notMem_empty c) x
  simpa [Weight.belowCount] using h

omit [Fintype I] in
theorem source_off (o : Labels I) (c d : Option I) (x : La k I) (h : c ≠ d) :
    contractL o c (blade {d} x) = 0 :=
  Weight.absent o (by simpa using h) x

omit [Fintype I] in
theorem mul_left (o : Labels I) (s : Finset (Option I)) (x y : La k I) :
    wedgeL o (blade ∅ x) (blade s y) = blade s (x*y) := by
  rw [Weight.blade_pair,if_pos (show Disjoint ∅ s by simp),empty_union]
  simp [HigherReconstruction.ContactFormal.Series.cross]

omit [Fintype I] in
theorem d_blade (c : Option I) (s : Finset (Option I)) (x : La k I) :
    dL c (blade s x) = blade s (applyCoordinate c x) := by
  funext t
  rw [Weight.d_apply,Weight.blade,Weight.blade]
  split
  · rfl
  exact map_zero _

omit [Fintype I] in
theorem du_blade (s : Finset (Option I)) (x : La k I) :
    du (blade s x) = blade s (up k I (-1) * uEuler x) := by
  funext t
  rw [du,carry,eu_at,Weight.blade,Weight.blade]
  split
  · rfl
  rw [map_zero,mul_zero]

#print axioms ordinary_zero
#print axioms at_constant
#print axioms at_eta
#print axioms at_theta
#print axioms at_vector
#print axioms contract_one
#print axioms source_off
#print axioms mul_left
#print axioms d_blade
#print axioms du_blade
end Control
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
