import HigherReconstruction.OddRoofGridRise
/-! Coefficients in a single Laurent degree. The exterior vector of a
translated monomial is unchanged. All Laurent dependence in a source
half bracket enters through the signed Euler derivative. -/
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
abbrev Vec (k I : Type) [Field k] := Finset (Option I) → MvPowerSeries I k
variable {X Y : Vec k I} {i : Key I}

def liftAt (a : ℤ) : Vec k I →ₗ[k] LP k I where
  toFun X s := mon a (X s)
  map_add' X Y := funext fun s =>
    map_add (Finsupp.lsingle a : MvPowerSeries I k →ₗ[k] La k I) (X s) (Y s)
  map_smul' c X := funext fun s =>
    map_smul (Finsupp.lsingle a : MvPowerSeries I k →ₗ[k] La k I) c (X s)

def basis (k : Type) [Field k] (j : Key I) : Vec k I :=
  fun s => if j.s = s then MvPowerSeries.monomial j.e (1:k) else 0

omit [Fintype I] [DecidableEq I] in
theorem read (t : Key I) (a : ℤ) (X : Vec k I) :
    Weight.entry t (liftAt a X) =
      if a=t.r then coeff t.e (X t.s) else 0 := by
  change coeff t.e ((Finsupp.single a (X t.s)) t.r) = _
  by_cases e : a=t.r
  · rw [if_pos e,e,Finsupp.single_eq_same]
  rw [if_neg e,Finsupp.single_eq_of_ne (Ne.symm e),map_zero]

omit [Fintype I] in
theorem lifted (k : Type) [Field k] (i : Key I) :
    Cut.keyAtom i (1:k) = liftAt i.r (basis k i) := by
  apply Weight.ext
  intro t
  rw [Cut.entry_keyAtom,read]
  obtain ⟨s,r,e⟩ := i
  obtain ⟨t,u,f⟩ := t
  by_cases hs : s=t
  · subst t
    by_cases hr : r=u
    · subst u
      simp [basis,coeff_monomial,eq_comm]
    simp [hr,Ne.symm hr]
  simp [basis,hs,Ne.symm hs]

omit [Fintype I] in
theorem raised (k : Type) [Field k] (i : Key I) (a : ℤ) :
    Cut.keyAtom (rise i a) (1:k) = liftAt (i.r+a) (basis k i) :=
  lifted k (rise i a)

def deriv (c : Option I) (r : ℤ) (X : Vec k I) : Vec k I :=
  fun s => Weight.DD c r (X s)

def increment (c : Option I) (X : Vec k I) : Vec k I :=
  match c with
  | none => -X
  | some _ => 0

omit [Fintype I] in
theorem deriv_shift (c : Option I) (r a : ℤ) (X : Vec k I) :
    deriv c (r+a) X = deriv c r X + (a:k) • increment c X := by
  funext s
  cases c with
  | some i => simp [deriv,Weight.DD,increment]
  | none =>
    simp only [deriv,Weight.DD,increment,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,
      Int.cast_add,add_mul,neg_add,smul_neg]
    rw [Int.cast_smul_eq_zsmul k,zsmul_eq_mul]

#print axioms read
#print axioms lifted
#print axioms raised
#print axioms deriv_shift
end Plane
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
