import HigherReconstruction.OddRoofGridMeet
/-! After translating each of two arbitrary Laurent exponents the
entire suspended bracket lies over their translated sum and its
ordinary power-series vector is affine in the two translations. -/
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

def base (k : Type) [Field k] (i j : Key I) : Vec k I :=
  Weight.χ k (deg i-1) •
    (scalarHalf o i.r (basis k i) (basis k j) -
      Weight.eps k (deg i) (deg j) • scalarHalf o j.r (basis k j) (basis k i))

def dLeft (k : Type) [Field k] (i j : Key I) : Vec k I :=
  Weight.χ k (deg i-1) • slope o (basis k i) (basis k j)

def dRight (k : Type) [Field k] (i j : Key I) : Vec k I :=
  -(Weight.χ k (deg i-1) • (Weight.eps k (deg i) (deg j) • slope o (basis k j) (basis k i)))

omit [Fintype I] [DecidableEq I] in
theorem affine (X Y A B : Vec k I) (a b c e : k) :
    c • ((X+a • A) - e • (Y+b • B)) =
      c • (X-e • Y) + a • (c • A) + b • (-(c • (e • B))) := by
  simp only [smul_sub,smul_add,smul_neg]
  rw [smul_comm e b,smul_comm c a,smul_comm c b]
  abel

theorem translated (k : Type) [Field k] (i j : Key I) (a b : ℤ) :
    pair o k (rise i a) (rise j b) =
      liftAt (i.r+j.r+(a+b))
        (base o k i j + (a:k) • dLeft o k i j + (b:k) • dRight o k i j) := by
  change Weight.χ k (deg (rise i a)-1) •
      Weight.br o (deg (rise i a)) (deg (rise j b))
        (Cut.keyAtom (rise i a) (1:k)) (Cut.keyAtom (rise j b) (1:k)) = _
  rw [rise_sign,Weight.br_apply,rise_eps,raised,raised,half_at,half_at,
    add_comm (j.r+b) (i.r+a),show i.r+a+(j.r+b)=i.r+j.r+(a+b) by omega,
    ← map_smul,← map_sub,← map_smul,half_shift,half_shift,affine]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem read_shift (t : Key I) (r a : ℤ) (X : Vec k I) :
    Weight.entry (rise t a) (liftAt (r+a) X) = Weight.entry t (liftAt r X) := by
  rw [read,read]
  simp only [rise,add_left_inj]

def pick (k : Type) [Field k] (i j t : Key I) : Vec k I →ₗ[k] k :=
  (Weight.entry t).comp (liftAt (i.r+j.r))

theorem coefficient (k : Type) [Field k] (i j t : Key I) (a b : ℤ) :
    Weight.entry (rise t (a+b)) (pair o k (rise i a) (rise j b)) =
      pick k i j t (base o k i j) + (a:k) * pick k i j t (dLeft o k i j) +
        (b:k) * pick k i j t (dRight o k i j) := by
  rw [translated,read_shift]
  change pick k i j t _ = _
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem finite_affine (hw : 1 < W) (R : Table P) (i j : Key I) (a b : ℤ) (ks : List (Key I)) :
    reducePair hw R o (rise i a) (rise j b) ks =
      ∑ t ∈ lane I hw (deg i+deg j) (Weight.wt W i + Weight.wt W j),
        (pick k i j t (base o k i j) + (a:k) * pick k i j t (dLeft o k i j) +
          (b:k) * pick k i j t (dRight o k i j)) • R (rise t (a+b)::ks) := by
  rw [reduce_rise]
  simp_rw [coefficient]

#print axioms affine
#print axioms translated
#print axioms read_shift
#print axioms coefficient
#print axioms finite_affine
end Plane
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
