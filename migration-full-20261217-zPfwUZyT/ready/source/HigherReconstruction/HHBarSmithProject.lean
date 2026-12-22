import HigherReconstruction.HHBarSmithCompare
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Projected equations suffice. This is the Taylor convention in Smith,
(2) and (4): one output letter only, not a supplied full bar map equality. -/

namespace Smith
variable {f : List A → Letters k B} {m : List A → Letters k A}
    {r : List B → Letters k B}

theorem square_relative (hm : Parity g g 1 m) :
    Relative LinearMap.id LinearMap.id
      ((insertionBar g m).comp (insertionBar g m)) := by
  let D := insertionBar g m
  let P := parity (k:=k) g
  let T := TensorProduct.map D (LinearMap.id : Words k A →ₗ[k] Words k A) +
           TensorProduct.map P D
  have odd : deconcat.comp D = T.comp deconcat := insertion_odd g m
  have eP : P.comp P = LinearMap.id := LinearMap.ext (twice g)
  have eD : P.comp D = -(D.comp P) := LinearMap.ext (insert_sign hm)
  have eT : T.comp T = TensorProduct.map (D.comp D) LinearMap.id +
      TensorProduct.map LinearMap.id (D.comp D) := by
    have s : TensorProduct.map (-(D.comp P)) D = -TensorProduct.map (D.comp P) D := by
      apply TensorProduct.ext'
      intro x y
      rw [TensorProduct.map_tmul,LinearMap.neg_apply,LinearMap.neg_apply,
        TensorProduct.map_tmul,TensorProduct.neg_tmul]
    unfold T
    simp only [LinearMap.add_comp,LinearMap.comp_add,← TensorProduct.map_comp,
      LinearMap.id_comp,LinearMap.comp_id,eP,eD,s]
    abel
  change deconcat.comp (D.comp D) = _
  rw [← LinearMap.comp_assoc,odd,LinearMap.comp_assoc,odd,← LinearMap.comp_assoc,eT]

theorem chain_detect (hf : Parity g h 0 f)
    (c : corestrict.comp ((expand f).comp (insertionBar g m)) =
      corestrict.comp ((insertionBar h r).comp (expand f))) :
    (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f) := by
  have ce : deconcat.comp (expand f) = (TensorProduct.map (expand f) (expand f)).comp
      deconcat := expand_is_coalgebra _
  have lhs : Relative (expand f) ((expand f).comp (parity g))
      ((expand f).comp (insertionBar g m)) := by
    have hi := insertion_odd g m
    unfold HigherReconstruction.BarCoderivation.Odd Relative at hi
    unfold Relative
    rw [← LinearMap.comp_assoc,ce,LinearMap.comp_assoc,hi]
    simp only [← LinearMap.comp_assoc,LinearMap.comp_add,← TensorProduct.map_comp,LinearMap.comp_id]
  have rhs : Relative (expand f) ((expand f).comp (parity g))
      ((insertionBar h r).comp (expand f)) := by
    have hi := insertion_odd h r
    have es : (expand f).comp (parity g) = (parity h).comp (expand f) :=
      (LinearMap.ext (expand_sign hf)).symm
    unfold HigherReconstruction.BarCoderivation.Odd Relative at hi
    unfold Relative
    rw [es,← LinearMap.comp_assoc,hi,LinearMap.comp_assoc,ce]
    simp only [← LinearMap.comp_assoc,LinearMap.add_comp,← TensorProduct.map_comp,LinearMap.id_comp]
  exact lhs.ext rhs (expand_empty _) (by rw [LinearMap.comp_apply,parity_one]; exact expand_empty _) c

/-- One-output version of Smith (2). -/
def Eq2 (g : A → ℤ) (m : List A → Letters k A) : Prop :=
  ∀ w, corestrict (rightBar g m (rightBar g m (word w))) = 0

/-- One-output version of Smith (4). -/
def Eq4 (g : A → ℤ) (h : B → ℤ) (m : List A → Letters k A)
    (r : List B → Letters k B) (f : List A → Letters k B) : Prop :=
  ∀ w, corestrict (expand f (rightBar g m (word w))) =
    corestrict (rightBar h r (expand f (word w)))

theorem eq2 (hm : Parity g g 1 m) :
    Eq2 g (adjust g m) ↔ (insertionBar g m).comp (insertionBar g m) = 0 := by
  constructor
  · intro c
    apply (square_relative hm).detect rfl rfl
    apply ext_word
    intro w
    simpa only [square_at hm,map_neg,neg_eq_zero,LinearMap.comp_apply,
      LinearMap.zero_apply] using c w
  · intro e w
    have z := LinearMap.congr_fun ((square hm).mpr e) (word w)
    rw [LinearMap.comp_apply,LinearMap.zero_apply] at z
    rw [z,map_zero]

theorem eq4 (hf : Parity g h 0 f) :
    Eq4 g h (adjust g m) (adjust h r) f ↔
    (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f) := by
  constructor
  · intro c
    have e : corestrict.comp ((expand f).comp (rightBar g (adjust g m))) =
        corestrict.comp ((rightBar h (adjust h r)).comp (expand f)) := ext_word c
    apply chain_detect hf
    apply LinearMap.ext
    intro x
    have b := LinearMap.congr_fun e (parity g x)
    simpa only [LinearMap.comp_apply,right_adjust,expand_sign hf,twice,map_neg,neg_inj] using b
  · intro e w
    exact congrArg corestrict (LinearMap.congr_fun ((chain hf).mpr e) (word w))

end Smith

#print axioms Smith.eq2
#print axioms Smith.eq4
end HigherReconstruction.Characteristic.Unfold
