import HigherReconstruction.DiagonalAngularFaceProduct
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace InteriorFace
variable [LinearOrder K] {b n r : ℕ}
abbrev Axes (r : ℕ) := Fin (2*r-3)
abbrev Vertices (r : ℕ) := Fin r
abbrev Fibre (K : Type z) [Field K] (r : ℕ) :=
  {x : Vertices r → K × K // Function.Injective x}

structure Edges (r : ℕ) where
  src : Axes r → Vertices r
  dst : Axes r → Vertices r
  proper : ∀ e, src e ≠ dst e

/-- Frame of the centred planar configuration modulo positive scale.
The angular tangent of the second point is retained; no rotation quotient. -/
structure Slice (K : Type z) [Field K] (r : ℕ) where
  domain : Type z
  points : domain → Fibre K r
  tangent : domain → Axes r → Vertices r → K × K

variable (U : Slice K r) (E : Edges r)

def rows (x : U.domain) : Matrix (Axes r) (Axes r) K :=
  Matrix.of fun i j => dArg
    ((U.points x).val (E.dst i) - (U.points x).val (E.src i))
    (U.tangent x j (E.dst i) - U.tangent x j (E.src i))

def density (x : U.domain) : K := (rows U E x).det

omit [LinearOrder K] in
theorem angular_unit (z : K × K) (h : radius z = 1) :
    dArg z (-z.2,z.1) = 1 := by
  rw [dArg,← h]
  simp only [radius,mul_neg,sub_neg_eq_add]
  rw [← radius,h,div_one]

theorem dimension (hr : 2 ≤ r) (hb : r ≤ b + 1) :
    Fintype.card (Axes r ⊕ Slot (b+1-r) n) + 1 = Fintype.card (Slot b n) := by
  rw [Fintype.card_sum,Fintype.card_fin,Angle.dimension,Angle.dimension]
  omega

variable (G : Graph (b+1-r) n) (A : Analytic K k)

structure Data where
  independent : (U.domain → K) → K
  chartIntegral : (U.domain × OpenChart K (b+1-r) n → K) → K
  cross : U.domain → OpenChart K (b+1-r) n → Matrix (Slot (b+1-r) n) (Axes r) K
  form : U.domain → OpenChart K (b+1-r) n →
    Matrix (Axes r ⊕ Slot (b+1-r) n) (Axes r ⊕ Slot (b+1-r) n) K
  block : ∀ x y, form x y = Matrix.fromBlocks (rows U E x) 0 (cross x y) (G.rows y.val)
  face : K
  sign : K
  restriction : face = sign * chartIntegral (fun z => (form z.1 z.2).det)
  fubini : chartIntegral (fun z => density U E z.1 * (G.rows z.2.val).det) =
    independent (density U E) * A.chart (b+1-r) n (fun y => (G.rows y.val).det)

omit [CharZero k] in
theorem interior_weight (M : Data U E G A) (hr : 2 ≤ r) (hb : r ≤ b + 1) :
    A.scalar (M.face / A.τ ^ (Fintype.card (Slot b n) - 1)) =
      A.scalar M.sign * A.scalar (M.independent (density U E) / A.τ ^ (2*r-3)) *
        (A.volumes (b+1-r) n).weight G := by
  have h := dimension (r:=r) (b:=b) (n:=n) hr hb
  have e : (fun z : U.domain × OpenChart K (b+1-r) n => (M.form z.1 z.2).det) =
    fun z => density U E z.1 * (G.rows z.2.val).det := by
    funext z
    rw [M.block,Matrix.det_fromBlocks_zero₁₂,density]
  rw [M.restriction,e,M.fubini,← h,Nat.add_sub_cancel,Fintype.card_sum,
    Fintype.card_fin,pow_add,Measure.weight]
  change A.scalar (_ / _) = A.scalar _ * A.scalar (_ / _) * A.scalar (_ / _)
  rw [← map_mul,← map_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

omit [LinearOrder K] in
theorem radial_zero (z : K × K) (t : K) :
    dArg z (t*z.1,t*z.2) = 0 := by
  unfold dArg
  have e : z.1*(t*z.2)-z.2*(t*z.1) = 0 := by ring
  rw [e,zero_div]

omit [LinearOrder K] in
theorem common_scale (z v : K × K) {t : K} (ht : t ≠ 0) :
    dArg (t*z.1,t*z.2) (t*v.1,t*v.2) = dArg z v := by
  unfold dArg radius
  change (t*z.1*(t*v.2)-t*z.2*(t*v.1)) /
    (t*z.1*(t*z.1)+t*z.2*(t*z.2)) = _
  rw [show t*z.1*(t*v.2)-t*z.2*(t*v.1) =
      t^2 * (z.1*v.2-z.2*v.1) by ring,
    show t*z.1*(t*z.1)+t*z.2*(t*z.2) = t^2 * (z.1*z.1+z.2*z.2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ ht)]

#print axioms common_scale
#print axioms radial_zero
#print axioms angular_unit
#print axioms dimension
#print axioms interior_weight
end InteriorFace

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

