import HigherReconstruction.HHAngularCFWedge
/-! Move each individual term back to its exact period. No appeal
to a parity-only projection or a global quasi-isomorphism. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]

variable (D : Ground k m) (v : Slot D.b m → I) (P : Palette k I)
  (j : Fin (D.b+1) → Key I) (w : Fin m → E P)

theorem charge_vertices (h : Large j) :
    Geometry.index (List.ofFn j) =
      2*(List.ofFn fun i => (j i).r).sum - 2*((D.b:ℤ)+1) + 1 := by
  have step (i : Fin (D.b+1)) :
      Weight.deg (j i).s (j i).r - 1 = 2*(j i).r - 2 := by
    simp only [Weight.deg,(h i).1,card_empty,Nat.cast_zero];omega
  rw [Geometry.index,List.map_ofFn,List.sum_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,step,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  ring

theorem count_wiring :
    ((columns m (wiring D v)).map List.length).sum = 2*D.b+m := by
  rw [columns_count]
  · rw [wiring,List.length_map,reverseSlots,Finset.length_sort,card_univ,dimension]
    omega
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact (D.target i).isLt

theorem grade_total (h : Large j) :
    degree (wt false P.g) (List.ofFn w) + Geometry.index (List.ofFn j) =
      (degree P.g ((List.ofFn w).map Prod.fst) + (((List.ofFn w).map Prod.fst).length:ℤ)
      - (((columns m (wiring D v)).map List.length).sum:ℤ) - 1) + step false * total D P j w := by
  rw [degree_wt,charge_vertices D j h,List.length_map,List.length_ofFn,
    count_wiring,origin,charge,step,total]
  omega

theorem placed {p : ℤ} {x : Exterior k I} (h : x ∈ Graph.layer k I p) (r : ℤ) :
    move false P.g (p - 1 + step false * r) (Graph.encode P x) =
      P.basic.repr (period k r • x) := by
  have hp : x ∈ HigherReconstruction.Characteristic.K.HExt.piece k I p := by
    apply Submodule.span_le.mpr _ h
    rintro _ ⟨v,rfl,rfl⟩
    exact wedge_degree _
  rw [shift_move,← P.shift_basic]
  apply congrArg (shift r)
  apply move_forget
  intro a ha
  have e : wt false P.g a + 1 = p := P.evenFrame.support hp a ha
  omega

theorem placement (h : Large j) :
    move false P.g (degree (wt false P.g) (List.ofFn w) + Geometry.index (List.ofFn j))
      (Graph.encode P (Graph.run P (columns m (wiring D v)) ((List.ofFn w).map Prod.fst))) =
      P.basic.repr (period k (total D P j w) • Graph.run P (columns m (wiring D v))
        ((List.ofFn w).map Prod.fst)) := by
  rw [grade_total D v P j w h]
  exact placed P (Graph.run_degree P _ _) _

#print axioms charge_vertices
#print axioms count_wiring
#print axioms grade_total
#print axioms placed
#print axioms placement
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
