import HigherReconstruction.LDChart

/-! The literal cochain-suspension convention b₁ = −d,
b₂(sa,sb) = (−1)^(deg a−1) s(ab). -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

namespace Coordinates
variable (P : Coordinates X)

def r : Letters k P.I ≃ₗ[k] X.val.T := P.b.repr.symm
def w (i : P.I) : ℤ := P.deg i - 1

theorem read_atom (i : P.I) : P.r (Finsupp.single i 1) = P.b i :=
  by rw [r,← P.b.repr_self,LinearEquiv.symm_apply_apply]

theorem actual_unit : P.r (Finsupp.single P.u 1) = 1 :=
  (P.read_atom P.u).trans P.un

def raw : List P.I → Letters k P.I
  | [a] => -P.b.repr (X.val.d (P.b a))
  | [a,b] => koszulSign k (P.w a) • P.b.repr (P.b a * P.b b)
  | _ => 0

def differential := insertionBar P.w P.raw

theorem raw_one (a : P.I) : P.r (P.raw [a]) = -X.val.d (P.b a) := by
  rw [raw,r,map_neg,LinearEquiv.symm_apply_apply]

theorem raw_two (a b : P.I) :
    P.r (P.raw [a,b]) = koszulSign k (P.w a) • (P.b a * P.b b) := by
  rw [raw,r,map_smul,LinearEquiv.symm_apply_apply]

theorem raw_zero : P.raw [] = 0 := rfl

theorem raw_long (a b c : P.I) (w : List P.I) : P.raw (a :: b :: c :: w) = 0 := rfl

theorem raw_degree (w : List P.I) (j : P.I) (hj : j ∈ (P.raw w).support) :
    P.w j = degree P.w w + 1 := by
  match w with
  | [] | _::_::_::_ => simp [raw] at hj
  | [a] =>
    rw [raw,Finsupp.support_neg] at hj
    have e := P.coeff _ _ (X.val.valid.shift (P.wt a)) j hj
    simp [degree,Coordinates.w,e]
  | [a,b] =>
    rw [raw] at hj
    have h := Finsupp.support_smul hj
    have e := P.coeff _ _ (X.val.valid.product (P.wt a) (P.wt b)) j h
    simp [degree,Coordinates.w,e]
    omega

#print axioms r
#print axioms w
#print axioms read_atom
#print axioms actual_unit
#print axioms raw
#print axioms differential
#print axioms raw_one
#print axioms raw_two
#print axioms raw_zero
#print axioms raw_long
#print axioms raw_degree
end Coordinates
end HigherReconstruction.HHPrimitive.Anchor.Local
end
