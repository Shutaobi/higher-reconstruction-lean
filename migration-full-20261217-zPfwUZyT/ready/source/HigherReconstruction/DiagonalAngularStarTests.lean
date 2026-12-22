import HigherReconstruction.DiagonalAngularStarFirst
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

/- Two explicit low arities. In the Euler case negative powers of the
period use exactly the same graph and acquire their signed integer factor. -/
def emptyCell (I : Type) [Fintype I] : Cell I 0 :=
  ⟨fun _ => 0,by simp⟩

def eulerCell (I : Type) [Fintype I] : Cell I 1 :=
  ⟨fun t => Option.elim t 1 (fun _ => 0), by simp [Fintype.sum_option]⟩

omit [DecidableEq I] in
theorem euler_word (i : Fin 1) : (eulerCell I).word i = none := by
  rw [Cell.word]
  generalize (eulerCell I).occ i = p
  rcases p with ⟨_|j,y⟩
  · rfl
  · exact Fin.elim0 y

omit [DecidableEq I] in
theorem empty_key (r : ℤ) :
    key (emptyCell I) (r,∅) = ⟨∅,r,0⟩ := by
  have h : Weight.CellLink.idx (emptyCell I) = 0 := by
    ext i
    rw [Weight.CellLink.idx_apply]
    rfl
  rw [key,h]
  simp [Small.Cell.count,emptyCell,Weight.CellLink.tag]

omit [DecidableEq I] in
theorem euler_key (r : ℤ) :
    key (eulerCell I) (r+1,∅) = ⟨{none},r,0⟩ := by
  have h : Weight.CellLink.idx (eulerCell I) = 0 := by
    ext i
    rw [Weight.CellLink.idx_apply]
    rfl
  rw [key,h]
  simp [Small.Cell.count,eulerCell,Weight.CellLink.tag,Finset.insertNone]

theorem average_empty (w : Fin 0 → E B) :
    average B (emptyCell I).word (letterTensor (B.basic ∘ w)) = 1 := by
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [order_nil,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul]

theorem average_euler (w : Fin 1 → E B) :
    average B (eulerCell I).word (letterTensor (B.basic ∘ w)) =
      ((w 0).2:k) • B.basic (w 0) := by
  have h (σ : Equiv.Perm (Fin 1)) :
      signedOrder B ((eulerCell I).word ∘ σ) (letterTensor (B.basic ∘ w)) =
        ((w 0).2:k) • B.basic (w 0) := by
    rw [ordered_apply,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,
        later_zero]
    simp [upper,signedRead,euler_word,trueRead,reducedEuler_norm,euler_basis]
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,Nat.factorial_one,Nat.cast_one,inv_one,one_smul]

theorem singleton_empty (r : ℤ) (w : Fin 0 → E B) :
    B.basic.repr.symm (Cut.singleton B o ⟨∅,r,0⟩ (List.ofFn w)) =
      period k r • (1 : Exterior k I) := by
  rw [← empty_key (I:=I) r,Cut.singleton_read,Cut.eulerTerm,average_empty,
      Weight.CellLink.vector_unit,empty_key,map_smul,LinearEquiv.symm_apply_apply]
  simp [Weight.χ,Cut.reorderEuler,Weight.eta]

theorem singleton_euler (r : ℤ) (w : Fin 1 → E B) :
    B.basic.repr.symm (Cut.singleton B o ⟨{none},r,0⟩ (List.ofFn w)) =
      ((w 0).2:k) • period k r • B.basic (w 0) := by
  rw [← euler_key (I:=I) r,Cut.singleton_read,Cut.eulerTerm,average_euler,
      Weight.CellLink.vector_unit,euler_key,map_smul,LinearEquiv.symm_apply_apply]
  have h : Weight.aboveCount o none {none} = 0 := by
    rw [Weight.aboveCount,Finset.filter_singleton]
    simp
  simp [Weight.χ,Cut.reorderEuler,h]

variable [LinearOrder K]

theorem evaluate_empty (r : ℤ) (w : Fin 0 → E B) (μ : Measure K k 0 0)
    (h : μ.scalar (μ.integrate (fun _ => 1)) = 1) :
    let js : Fin 1 → Weight.Key I := fun _ => ⟨∅,r,0⟩
    mixed o js w μ (rows B o js 0) = period k r • (1 : Exterior k I) := by
  have hw : μ.weight (graph 0) = ((Nat.factorial 0:k)⁻¹) := by
    rw [weight]
    simpa using h
  exact (evaluate_row B o _ w μ hw).trans (singleton_empty B o r w)

theorem evaluate_euler (r : ℤ) (w : Fin 1 → E B) (μ : Measure K k 0 1)
    (h : μ.scalar (μ.integrate (fun x => 2 / (x.val (.inr 0)^2 + 1))) = 1) :
    let js : Fin 1 → Weight.Key I := fun _ => ⟨{none},r,0⟩
    mixed o js w μ (rows B o js 1) = ((w 0).2:k) • period k r • B.basic (w 0) := by
  have hw : μ.weight (graph 1) = ((Nat.factorial 1:k)⁻¹) := by
    rw [weight]
    simpa using h
  exact (evaluate_row B o _ w μ hw).trans (singleton_euler B o r w)

#print axioms average_empty
#print axioms average_euler
#print axioms singleton_empty
#print axioms singleton_euler
#print axioms evaluate_empty
#print axioms evaluate_euler

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

