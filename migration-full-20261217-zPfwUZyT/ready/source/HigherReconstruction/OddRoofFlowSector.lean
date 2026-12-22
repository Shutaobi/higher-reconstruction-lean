import HigherReconstruction.OddRoofFlowGraph
import HigherReconstruction.OddRoofFlowRead
/-! The aerial count is read from the Laurent exponent change on
arbitrary mixed words. This is a property of the actual graph
correction, not a vanishing claim for higher Taylor maps. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


open Graph
variable (P : Palette k I) (N : Network P)
  {w : List (E P)} {j : E P} {n : ℕ}

omit [CharZero k] in
theorem exterior_origin (w : List (E P)) :
    degree (exterior P) w = origin P.g w + (w.length:ℤ) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons,Nat.cast_succ]
    change exterior P x + degree (exterior P) w =
      P.g x.1 + origin P.g w + ((w.length:ℤ)+1)
    rw [ih,Palette.g,exterior]
    omega

theorem angular_sector (h : angularRow P N n w j ≠ 0) :
    n+3 ≤ w.length ∧ j.2 = (w.map Prod.snd).sum + (n:ℤ)+1 ∧
    changeInt P false w j = 2-(w.length:ℤ) ∧
    changeExt P w j = 2-(w.length:ℤ)-2*((n:ℤ)+1) := by
  classical
  have hs := Finsupp.mem_support_iff.mpr h
  rw [angularRow,lift,Unfold.even_sign,one_smul,Unfold.move,Finsupp.lmapDomain_apply] at hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (Finsupp.mapDomain_support hs)
  obtain ⟨J,hJ,hb⟩ := Graph.witness hb
  have e : J.shape.valence.length = n+1 := eq_of_beq (List.mem_filter.mp hJ).2
  obtain ⟨hl,hp⟩ := J.support hb
  rw [List.length_map,e] at hl
  rw [e,Nat.cast_succ] at hp
  have g : P.g b = origin P.g w+1-2*((n:ℤ)+1) := hp
  refine ⟨by omega,?_,?_,?_⟩
  · simp only [degree_wt,Unfold.charge,step,g]
    omega
  · simp only [changeInt,sum_internal,internal,wt,step,degree_wt,Unfold.charge,g]
    omega
  · rw [changeExt,exterior_origin]
    simp only [exterior]
    rw [Palette.g] at g
    omega

theorem angular_charge (h : angularRow P N n w j ≠ 0) :
    weight P (W:ℤ) false w j =
      ((W:ℤ)-1)*((w.length:ℤ)-2)-2*((n:ℤ)+1) := by
  obtain ⟨_,_,a,b⟩ := angular_sector P N h
  rw [weight,a,b]
  ring

theorem angular_estimate (hW : 3 < W) (h : angularRow P N n w j ≠ 0) :
    ((W:ℤ)-3)*((n:ℤ)+1) ≤ weight P (W:ℤ) false w j := by
  have hl := (angular_sector P N h).1
  rw [angular_charge P N h]
  have l := mul_le_mul_of_nonneg_left (show (n:ℤ)+1 ≤ (w.length:ℤ)-2 by omega)
    (show 0 ≤ (W:ℤ)-1 by omega)
  linarith

theorem angular_unique {m : ℕ} (h : angularRow P N n w j ≠ 0)
    (g : angularRow P N m w j ≠ 0) : n = m := by
  have e := (angular_sector P N h).2.1
  have d := (angular_sector P N g).2.1
  omega

#print axioms exterior_origin
#print axioms angular_sector
#print axioms angular_charge
#print axioms angular_estimate
#print axioms angular_unique
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
