import HigherReconstruction.HHAngularCFShuffle
/-! Absorb the Hochschild differential into the suspended multiplication
as zeroth Taylor value. No division by two is needed if one chooses a
representative with the distinguished position on the left. -/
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

def augment (R : Grid.Table P) : Grid.Table P :=
  fun js => if js = [] then Taylor.mu₀ P else R js

theorem binary (R : Grid.Table P) (x y : E P) :
    augment R [] [x,y] =
      Weight.χ k (wt false P.g x) • P.basic.repr (P.basic x * P.basic y) := by
  rw [augment,if_pos rfl]
  rfl

theorem top_left (R : Grid.Table P) (j : Fin n → Key I) (h : 0 < n) :
    ordered (augment R) j ∅ =
      dAt P .even (Grid.index (List.ofFn j)) (R (List.ofFn j)) := by
  have H : List.ofFn j ≠ [] := fun e => by
    have := congrArg List.length e
    simp at this
    omega
  have χ₀ : Weight.χ k 0 = 1 := by simp [Weight.χ]
  rw [ordered,sublist_empty,compl_empty,sublist_full,Grid.outside,
    show cross j ∅ = 0 by simp [cross],χ₀,one_smul,
    show Grid.index ([] : List (Key I)) = 1 by simp [Grid.index],sub_self,χ₀,one_smul,
    augment,if_pos rfl,augment,if_neg H,dAt,raw,Taylor.δ_eval,Taylor.dg₀_m]
  rfl

theorem top_right (R : Grid.Table P) (j : Fin n → Key I) (h : 0 < n) :
    ordered (augment R) j univ =
      dAt P .even (Grid.index (List.ofFn j)) (R (List.ofFn j)) := by
  rw [complement,compl_univ,top_left R j h]

theorem top_zero (R : Grid.Table P) (h : R [] = 0) (j : Fin n → Key I) :
    ordered R j univ = 0 := by
  rw [complement,compl_univ,ordered,sublist_empty,Grid.outside,h,br,
      ← Taylor.bracketL_eval,map_zero,LinearMap.zero_apply,smul_zero,smul_zero]

theorem internal (R : Grid.Table P) (j : Fin n → Key I) (s : Finset (Fin n))
    (a : s ≠ ∅) (b : s ≠ univ) :
    ordered (augment R) j s = ordered R j s := by
  have c : sᶜ ≠ ∅ := by
    intro e
    exact b (by simpa using congrArg HasCompl.compl e)
  simp only [ordered,Grid.outside,augment,sublist_nil,if_neg a,if_neg c]

theorem absorb (R : Grid.Table P) (h : R [] = 0) (j : Fin n → Key I) (i : Fin n) :
    unordered (augment R) j i = Grid.LHS R j := by
  let S := (univ : Finset (Finset (Fin n))).filter (fun t => i ∈ t)
  let D := dAt P .even (Grid.index (List.ofFn j)) (R (List.ofFn j))
  have a : (univ : Finset (Fin n)) ∈ S := mem_filter.mpr ⟨mem_univ _,mem_univ _⟩
  have E (s : Finset (Fin n)) (hs : s ∈ S) :
      ordered (augment R) j s = (if s = univ then D else 0) + ordered R j s := by
    by_cases v : s = univ
    · subst s
      rw [top_right R j (Nat.zero_le i.val |>.trans_lt i.isLt),if_pos rfl,
        top_zero R h,add_zero]
    · have t : s ≠ ∅ := (nonempty_iff_ne_empty.mpr (by
        intro he
        have e := (mem_filter.mp hs).2
        rw [he] at e
        exact notMem_empty _ e)).ne_empty
      rw [internal R j s t v,if_neg v,zero_add]
  change ∑ s ∈ S,ordered (augment R) j s = D + (2:k)⁻¹ • ∑ s,ordered R j s
  rw [sum_congr rfl E,sum_add_distrib,Finset.sum_ite_eq',if_pos a,polarization R j i]
  rfl

theorem absorb_all (R : Grid.Table P) (h : R [] = 0) (j : Fin n → Key I) (hn : 0 < n) :
    (2:k)⁻¹ • ∑ s, ordered (augment R) j s = Grid.LHS R j := by
  rw [polarization (augment R) j ⟨0,hn⟩,absorb R h]

theorem zero_arity (R : Grid.Table P) (h : R [] = 0) (o : Weight.Labels I)
    (j : Fin 0 → Key I) : Grid.LHS R j = sourceBoundary R o j := by
  have empty (s : Finset (Fin 0)) : s = ∅ :=
    eq_empty_of_forall_notMem fun i => Fin.elim0 i
  have t (s : Finset (Fin 0)) : Grid.sublist j s = [] := (sublist_nil _ _).mpr (empty s)
  have e : List.ofFn j = [] := (sublist_full j).symm.trans (t _)
  simp only [Grid.LHS,e,h,map_zero,t,sourceBoundary,incoming,Grid.outside,
    br,← Taylor.bracketL_eval,smul_zero,sum_const_zero,add_zero]

#print axioms binary
#print axioms top_left
#print axioms top_right
#print axioms internal
#print axioms absorb
#print axioms absorb_all
#print axioms zero_arity
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
