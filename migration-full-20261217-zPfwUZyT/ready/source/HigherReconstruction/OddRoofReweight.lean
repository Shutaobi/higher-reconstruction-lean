import HigherReconstruction.OddRoofDilate
/-! The complete graph correction has a vertex count grading.
Changing the period by c multiplies the r-vertex part by c⁻ʳ.
There is no hypothesis on analytic graph integrals here. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]

open Graph
variable {T : Palette k I}

def perVertex (c : kˣ) (G : Summand T) : Summand T where
  shape := G.shape
  weight w := (c^(G.shape.valence.length:ℤ)).val * G.weight w
  missed s hs h w := by rw [G.missed s hs h w,mul_zero]

theorem perVertex_value (c : kˣ) (G : Summand T) (w : List T.S) :
    (perVertex c G).eval w = (c^(G.shape.valence.length:ℤ)).val • G.eval w := by
  rw [Summand.eval,Summand.eval,smul_smul];rfl

theorem perVertex_exact (c : kˣ) (G : Summand T) (w : List T.S) :
    (perVertex c G).eval w = dilate T.g (degree T.g w+1) c (G.eval w) := by
  rw [perVertex_value]
  apply Finsupp.ext
  intro b
  rw [dilate_eval,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : G.eval w b = 0
  · rw [h,mul_zero,mul_zero]
  have e := (G.support (Finsupp.mem_support_iff.mpr h)).2
  rw [show exponent T.g (degree T.g w+1) b = G.shape.valence.length by unfold exponent;omega]

theorem correction_exact (c : kˣ) (G : List (Summand T)) (w : List T.S) :
    correction (G.map (perVertex c)) w = dilate T.g (degree T.g w+1) c (correction G w) := by
  induction G with
  | nil => exact (map_zero _).symm
  | cons J G ih =>
    change (perVertex c J).eval w + correction (G.map (perVertex c)) w =
      dilate T.g (degree T.g w+1) c (J.eval w + correction G w)
    rw [map_add,perVertex_exact,ih]

def changed (c : kˣ) (Y : Network T) : Network T where
  terms n := (Y.terms n).map (perVertex c)

theorem product_exact (c : kˣ) (a b : T.S) :
    dilate T.g (degree T.g [a,b]+1) c (T.times a b) = T.times a b := by
  classical
  apply Finsupp.ext
  intro d
  rw [dilate_eval]
  by_cases h : d ∈ (T.times a b).support
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    have he := T.product_grade a b z hz
    rw [wt,T.product_zero a b z hz,mul_zero,add_zero] at he
    have e : exponent T.g (degree T.g [a,b]+1) z.1 = 0 := by
      simp only [exponent,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he]
      omega
    rw [e,zpow_zero,show (1:kˣ).val=1 from rfl,one_mul]
  · simp only [Finsupp.mem_support_iff,not_not] at h
    rw [h,mul_zero]

theorem changed_m (c : kˣ) (Y : Network T) (w : List T.S) :
    (changed c Y).m w = dilate T.g (degree T.g w+1) c (Y.m w) := by
  match w with
  | [] | [_] | _::_::_::_ => exact correction_exact c (Y.terms _) _
  | [a,b] =>
    rw [Network.m,Network.m,map_add,map_smul,product_exact]
    exact congrArg (_ + ·) (correction_exact c (Y.terms 2) [a,b])

#print axioms perVertex_value
#print axioms perVertex_exact
#print axioms correction_exact
#print axioms product_exact
#print axioms changed_m
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
