import HigherReconstruction.HHBarCharBiOrdinaryCupCapRead

/-! The actual word read of composition with the suffix cap. This is a
statement on all middle words, not yet the assertion that the cap is a
bimodule chain lift or a derived cup comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

theorem algebraicCapTerm_evaluate (n m : ℤ) (f h : Co k A) (a b : L k A) (l r : List A) :
    evaluate D n f (algebraicCapTerm D m h a b l r) =
      koszulSign k (m*degree g l) •
        D.mul (θ g (n+m) a) (D.mul (D.mul (f (word l)) (h (word r))) (θ g 1 b)) := by
  rw [algebraicCapTerm,map_smul,eval_cell,theta_mul,theta_twice,← theta_add,D.assoc]

theorem algebraicCapCell_cupCompose (n m : ℤ) (f h : Co k A) (a b : L k A) (w : List A) :
    evaluate D n f (algebraicCapCell D m h a b (word w)) =
      evaluate D (n+m) (algebraicCup D m f h) (letter a * word w * letter b) := by
  rw [algebraicCapCell_word,map_list_sum,eval_cell,algebraicCup_word]
  let push : L k A →ₗ[k] L k A :=
    (D.mul (θ g (n+m) a)).comp (D.mul.flip (θ g 1 b))
  let leftTerm : List A × List A → V k A :=
    fun x => algebraicCapTerm D m h a b x.1 x.2
  let rightTerm : List A × List A → L k A :=
    fun x => koszulSign k (m*degree g x.1) • D.mul (f (word x.1)) (h (word x.2))
  change (((splits w).map leftTerm).map (evaluate D n f)).sum =
    push (((splits w).map rightTerm).sum)
  rw [map_list_sum,List.map_map,List.map_map]
  have hterm : (evaluate D n f) ∘ leftTerm = push ∘ rightTerm := by
    funext x
    rcases x with ⟨l,r⟩
    change evaluate D n f (algebraicCapTerm D m h a b l r) =
      push (koszulSign k (m*degree g l) • D.mul (f (word l)) (h (word r)))
    rw [algebraicCapTerm_evaluate]
    exact (map_smul push _ _).symm
  rw [hterm]

#print axioms algebraicCapTerm_evaluate
#print axioms algebraicCapCell_cupCompose
end HigherReconstruction.Characteristic.DiagonalBar
