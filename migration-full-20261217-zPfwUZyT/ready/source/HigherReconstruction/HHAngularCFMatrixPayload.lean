import HigherReconstruction.HHAngularCFMatrixGrades
import HigherReconstruction.OddRoofCFProject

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
namespace Matrix
open Grid.CFSource


variable (o : Weight.Labels I)

def supply (a : Axis b I → ℕ) : Vertex b m → (Option I → ℕ) :=
  Sum.elim (fun i r => a (i,r)) (fun _ => 0)

def payload (a : Axis b I → ℕ) (x : Inputs (Vertex b m) k I) : Vertex b m → LP k I :=
  fun v => Relabel.slot o (supply a v) (x v)

def encoded (a : Axis b I → ℕ) (x : Inputs (Vertex b m) k I) :=
  word (payload o a x)

theorem output (a : Axis b I → ℕ) (x : Inputs (Vertex b m) k I) :
    finish (Relabel.project o) (encoded o a x) =
      if a = 0 then ((vertices b m).map x).prod else 0 := by
  rw [encoded,finish_word]
  split
  · rename_i ha
    subst a
    congr 1
    apply List.map_congr_left
    intro v _
    rw [Function.comp_apply,payload,Relabel.project_slot,if_pos]
    cases v <;> rfl
  · rename_i ha
    obtain ⟨⟨i,r⟩,u⟩ := Function.ne_iff.mp ha
    have v : supply (m:=m) a (.inl i) ≠ 0 := fun h => u (congrFun h r)
    have e : (Sum.inl i : Vertex b m) ∈ vertices b m := by
      rw [← List.mem_toFinset,vertices_complete];exact mem_univ _
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨_,e,?_⟩
    rw [Function.comp_apply,payload,Relabel.project_slot,if_neg v]

theorem decrement (a : Axis b I → ℕ) (i : Fin (b+1)) (r : Option I) :
    supply (m:=m) (remaining a (i,r)) (.inl i) =
      Relabel.spend (supply (m:=m) a (.inl i)) r := by
  funext t
  simp [supply,remaining,Relabel.spend]

theorem untouched (a : Axis b I → ℕ) (i : Fin (b+1)) (r : Option I) (v : Vertex b m)
    (h : v ≠ .inl i) : supply (remaining a (i,r)) v = supply a v := by
  cases v with
  | inl j => funext t; simp [supply,remaining,show j ≠ i from fun e => h (congrArg _ e)]
  | inr j => rfl

variable (P : Palette k I) (j : Fin (b+1) → Key I) (w : Fin m → E P)

def start : Space k I b m :=
  word (Sum.elim (Grid.CFSource.ordinary k o ∘ j) (fun i => Relabel.slot o 0 (P.basic (w i))))

theorem enter :
    start o P j w =
      Weight.χ k (eulerMove o (profile j)) • encoded o (stock (profile j)) (sample o j w) := by
  let a : Vertex b m → k := Sum.elim (Grid.CFSource.phase k o ∘ j) (fun _ => 1)
  have h : ∏ v,a v = Weight.χ k (eulerMove o (profile j)) := by
    rw [Fintype.prod_sum_type]
    simp only [a,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,prod_const_one,mul_one]
    exact Relabel.move k o j
  rw [← h,encoded,← word_smul,start]
  congr 1
  funext v
  rcases v with i|i
  · have e : supply (m:=m) (stock (profile j)) (.inl i) = Relabel.counts (j i) := by
      funext r; cases r <;> rfl
    rw [Sum.elim_inl,Function.comp_apply,Relabel.start,payload,e]
    rfl
  · exact (one_smul k _).symm

#print axioms output
#print axioms decrement
#print axioms untouched
#print axioms enter
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
