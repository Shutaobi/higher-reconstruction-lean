import HigherReconstruction.HHAngularCFSwap
import HigherReconstruction.HHAngularCFReindex
import HigherReconstruction.HHAngularCFAlternating
import HigherReconstruction.DiagonalAngularSlotOrientation

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

open Cubic
variable (P : Palette k I) (x : Inputs (Vertex b m) k I) (a : ℤ)

def launch (t : List (Slot b m)) : Exterior k I :=
  Weight.χ k (a + orderSum (pair G c) t) • volume G c P t x

theorem launch_odd {p : Profile b I} (h : binds G c p) :
    Alternates (launch G c P x a) := by
  intro l r u w ne
  have q := order_swap (pair G c) l u w r
  have j := interchange G c u w h ne
  have h' : (a + orderSum (pair G c) (l++u::w::r) + shared G c u w) % 2 =
      (a + orderSum (pair G c) (l++w::u::r) + 1) % 2 := by omega
  rw [launch,launch,swap_volume G c u w P x l r,← mul_smul,
      ← Weight.sign_sum,Weight.sign_congr h',Weight.sign_step,neg_smul]

theorem launch_sign {p : Profile b I} (h : binds G c p) (π : Equiv.Perm (Slot b m)) :
    launch G c P x a ((reverseSlots b m).map π) =
      ((Equiv.Perm.sign π : ℤ):k) • launch G c P x a (reverseSlots b m) :=
  alternating_sign _ (k:=k) (launch_odd G c P x a h) _ slots_total slots_unique π

variable (o : Weight.Labels I) (j : Fin (b+1) → Key I) (w : Fin m → E P)
  [LinearOrder K] (A : Star.Analytic K k)

theorem evaluate_pull (h : binds G c (profile j)) (π : Equiv.Perm (Slot b m)) :
    tensor P o j w (A.volumes b m) (pull G π) (c ∘ π) =
    ((A.volumes b m).weight (pull G π) * (multiplicity (profile j) : k)) •
      launch G c P (sample o j w) (eulerMove o (profile j) + common G c (exactDegree P j w))
        ((reverseSlots b m).map π) := by
  have h' := (binding_pull G c π _).mpr h
  simp only [Cubic.tensor,h'.occurrences,exponent_pull,launch,volume,onVertex,arrival,volume_pull,
    add_assoc,mul_smul]

theorem tensor_pull (h : binds G c (profile j)) (π : Equiv.Perm (Slot b m)) :
    tensor P o j w (A.volumes b m) (pull G π) (c ∘ π) =
    tensor P o j w (A.volumes b m) G c := by
  have ide := evaluate_pull G c P o j w A h (1 : Equiv.Perm (Slot b m))
  have s : (A.volumes b m).weight (pull G π) =
      ((Equiv.Perm.sign π : ℤ) : k) * (A.volumes b m).weight G :=
    A.permute_weight (decorate P o G c (profile j)) π
  rw [evaluate_pull G c P o j w A h π,s,launch_sign G c _ _ _ h π]
  change Cubic.tensor _ _ _ _ _ G c = (Measure.weight _ G * _) •
    launch G c P _ _ ((reverseSlots b m).map id) at ide
  rw [List.map_id] at ide
  rw [ide]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with a|a <;> simp [a]

#print axioms launch_odd
#print axioms launch_sign
#print axioms evaluate_pull
#print axioms tensor_pull
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
