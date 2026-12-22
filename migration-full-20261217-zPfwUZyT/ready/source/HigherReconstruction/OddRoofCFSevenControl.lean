import HigherReconstruction.OddRoofCFSeven
import HigherReconstruction.OddRoofCFHorizontal
import HigherReconstruction.OddRoofSymGuard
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

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

variable [CharZero k]


namespace Indexed

open CFSource CFSource.Control

omit [CharZero k] in
theorem unit_pair (o : Weight.Labels I) (k : Type) [Field k] (i : I) :
    pair o k (vector i) (label (some i) 0) = Cut.keyAtom (constant I 0) (1:k) := by
  apply Weight.ext
  intro t
  apply neg_injective
  rw [← match_entry,CFSource.B,bilateral,
    show deg (vector i)+1 = 0 by simp [deg,Weight.deg,vector],
    show deg (label (some i) 0)+1 = 1 by simp [deg,Weight.deg,label],
    hit_theta,if_pos rfl,reverse_theta,smul_zero,add_zero,map_neg,read_ordinary,
    Cut.entry_keyAtom]

omit [CharZero k] in
theorem scalar_inside (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (i : I) :
    inside hw R o [vector i,label (some i) 0] [] = R [constant I 0] := by
  have e := pair_slice (W:=W) o k (vector i) (label (some i) 0)
  rw [unit_pair] at e
  have hc := (lane_iff (I:=I) (j:=constant I 0) hw
    (p:=deg (vector i)+deg (label (some i) 0))
    (r:=wt W (vector i)+wt W (label (some i) 0))).mpr (by
      by_contra h
      have d := e (constant I 0) h
      rw [Cut.entry_keyAtom,if_pos rfl] at d
      exact one_ne_zero d)
  rw [inside,reducePair,unit_pair,sum_eq_single_of_mem _ hc]
  · rw [Cut.entry_keyAtom,if_pos rfl,one_smul]
  intro j _ hn
  rw [Cut.entry_keyAtom,if_neg hn,zero_smul]

def test (i : I) : Fin 2 → Key I := ![vector i,label (some i) 0]

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem test_poly (i : I) (n : Fin 2) : 0 ≤ (test i n).r := by
  fin_cases n <;> exact le_rfl

omit [CharZero k] in
theorem rhs_scalar (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (i : I) :
    RHS hw R o (test i) = R [constant I 0] := by
  rw [RHS,sum_eq_single_of_mem univ (mem_univ _)]
  · have hu : sublist (test i) univ = [vector i,label (some i) 0] := by
      simp [sublist,Probe.order,List.finRange_succ,test]
    have he : sublist (test i) ∅ = [] := by simp [sublist,Probe.order]
    rw [hu,Finset.compl_univ,he,scalar_inside]
    simp [koszul,Weight.χ]
  intro s _ hs
  have h : s.card ≠ 2 := by
    intro hh
    exact hs (eq_univ_of_card s (by rw [hh,Fintype.card_fin]))
  rw [vanishes_other hw R o _ s h,smul_zero]

theorem scalar_input (R : Table P) (o : Weight.Labels I) (i : I) :
    ordinary R o 2 (polarized k (test i)) = R [constant I 0] := by
  rw [← ordinary_at (show 1<2 by decide),rhs_scalar,Sym.single]

#print axioms unit_pair
#print axioms scalar_inside
#print axioms test_poly
#print axioms rhs_scalar
#print axioms scalar_input
end Indexed
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
