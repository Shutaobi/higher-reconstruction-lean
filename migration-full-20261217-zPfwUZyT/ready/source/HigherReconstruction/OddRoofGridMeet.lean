import HigherReconstruction.OddRoofGridPlane
/-! Unspecialized exterior contractions over ordinary power series.
The Laurent coefficient of every term can be removed before summing. -/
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

namespace Plane
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open MvPowerSeries
variable {X Y : Vec k I} {i : Key I}

variable (o : Weight.Labels I)

def remove (c : Option I) (Y : Vec k I) (s : Finset (Option I)) :=
  if c ∈ s then 0 else (-1 : MvPowerSeries I k) ^
    (s.filter (fun j => Weight.order o j c)).card * Y (insert c s)

def meet (c : Option I) (Y : Vec k I) : Vec k I →ₗ[k] Vec k I where
  toFun X s := ∑ a ∈ s.powerset, (-1 : MvPowerSeries I k) ^
    ContactFormal.Series.cross (Weight.order o) a (s \ a) * X a * remove o c Y (s \ a)
  map_add' X Z := by
    funext s
    simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' t X := by
    funext s
    simp only [Pi.smul_apply,mul_smul_comm,smul_mul_assoc,smul_sum,RingHom.id_apply]

omit [Fintype I] in
theorem take_remove (c : Option I) (r : ℤ) (Y : Vec k I) (s : Finset (Option I)) :
    contract (Weight.order o) c (liftAt r Y) s = mon r (remove o c Y s) := by
  rw [contract,remove]
  split
  · exact (map_zero (Finsupp.lsingle r : MvPowerSeries I k →ₗ[k] La k I)).symm
  exact Weight.sign_mon _ _ _

omit [Fintype I] in
theorem take_meet (c : Option I) (r b : ℤ) (X Y : Vec k I) :
    (fun s => ContactFormal.Series.wedge (Weight.order o) (fun a => applyCoordinate c (liftAt r X a))
       (contract (Weight.order o) c (liftAt b Y)) s) =
    liftAt (r+b) (meet o c Y (deriv c r X)) := by
  funext s
  let f : MvPowerSeries I k →ₗ[k] La k I := Finsupp.lsingle (r+b)
  change ContactFormal.Series.wedge _ _ _ s = f (∑ a ∈ s.powerset, (-1 : MvPowerSeries I k) ^
    ContactFormal.Series.cross (Weight.order o) a (s \ a) * Weight.DD c r (X a) *
      remove o c Y (s \ a))
  rw [ContactFormal.Series.wedge,map_sum]
  apply sum_congr rfl
  intro a _
  rw [take_remove]
  change (-1 : La k I) ^ _ * applyCoordinate c (mon r (X a)) * _ = _
  rw [Weight.derivative_mon,Weight.sign_mon,mon,mon,AddMonoidAlgebra.single_mul_single]
  rfl

def scalarHalf (r : ℤ) (X Y : Vec k I) :=
  ∑ c, meet o c Y (deriv c r X)

def slope (X Y : Vec k I) :=
  ∑ c, meet o c Y (increment c X)

theorem half_shift (r a : ℤ) (X Y : Vec k I) :
    scalarHalf o (r+a) X Y = scalarHalf o r X Y + (a:k) • slope o X Y := by
  simp only [scalarHalf,slope,deriv_shift,map_add,map_smul,sum_add_distrib,smul_sum]

theorem half_at (r b : ℤ) (X Y : Vec k I) :
    Weight.half o (liftAt r X) (liftAt b Y) = liftAt (r+b) (scalarHalf o r X Y) := by
  rw [scalarHalf,map_sum]
  funext s
  rw [Weight.half,sum_apply]
  apply sum_congr rfl
  intro i _
  exact congrFun (take_meet o i r b X Y) s

#print axioms take_remove
#print axioms take_meet
#print axioms half_shift
#print axioms half_at
end Plane
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
