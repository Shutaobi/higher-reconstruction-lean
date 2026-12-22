import HigherReconstruction.HHAngularCFStock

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



namespace Cross


abbrev Axis (b : ℕ) (I : Type) := Fin (b+1) × Option I

def stock (a : Profile b I) : Axis b I → ℕ
  | (i,some x) => (a i).2 x
  | (i,none) => (Weight.eta (a i).1).toNat

def site (G : Graph b m) (c : Colour b m I) (e : Slot b m) : Axis b I :=
  (G.src e,c e)

def schedule (G : Graph b m) (c : Colour b m I) : List (Axis b I) :=
  (reverseSlots b m).map (site G c)

variable (G : Graph b m) (c : Colour b m I) (a : Profile b I)

theorem count (i : Fin (b+1)) (x : Option I) :
    @List.count (Axis b I) instBEqOfDecidableEq (i,x) (schedule G c) = (fibre G c i x).card := by
  letI : BEq (Axis b I) := instBEqOfDecidableEq
  rw [schedule,List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (slots_unique.filter _)]
  congr 1
  ext e
  simp [Function.comp,site,fibre,outgoing,slots_total]

theorem matches_iff : matchesAll (stock a) (schedule G c) ↔ binds G c a := by
  unfold matchesAll binds
  constructor
  · intro h i
    refine ⟨fun x => (count G c i (some x)).symm.trans (h _),?_⟩
    have p := h (i,none)
    rw [count,stock] at p
    unfold Weight.eta at p ⊢
    split <;> split at p <;> first | contradiction | omega
  · rintro h ⟨i,_|x⟩
    · rw [count,stock,← (h i).2,Int.toNat_natCast]
    · exact (count G c i (some x)).trans ((h i).1 x)

theorem factorial : (∏ u, (stock a u).factorial) = multiplicity a := by
  rw [Fintype.prod_prod_type,multiplicity]
  apply prod_congr rfl
  intro i _
  have t : (stock a (i,none)).factorial = 1 := by
    rw [stock,Weight.eta]
    split <;> rfl
  rw [Fintype.prod_option,t,one_mul]
  rfl

/-- No pruning is assumed: wrong counts vanish, even if a too-large
count was reached before evaluation on the other vertices. -/
theorem debit :
    consume (stock a) (schedule G c) =
      if binds G c a then Fintype.card (Choices G c) else 0 := by
  rw [consume_formula,matches_iff,factorial]
  split
  · rename_i h; exact h.occurrences.symm
  · rfl

#print axioms count
#print axioms matches_iff
#print axioms factorial
#print axioms debit
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
