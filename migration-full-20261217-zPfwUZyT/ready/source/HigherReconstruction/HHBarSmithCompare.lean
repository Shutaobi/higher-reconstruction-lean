import HigherReconstruction.HHBarSmithRight
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! The right and left insertion laws are equivalent, with no change at
all to the Taylor components of the morphism (Smith (4)). -/
namespace Smith
variable {f : List A → Letters k B} {m : List A → Letters k A}
    {r : List B → Letters k B}

theorem square_at (hm : Parity g g 1 m) (x : Words k A) :
    rightBar g (adjust g m) (rightBar g (adjust g m) x) =
      -insertionBar g m (insertionBar g m x) := by
  rw [right_adjust,right_adjust,map_neg,insert_sign hm,twice,neg_neg]

theorem square (hm : Parity g g 1 m) :
    (rightBar g (adjust g m)).comp (rightBar g (adjust g m)) = 0 ↔
    (insertionBar g m).comp (insertionBar g m) = 0 := by
  simp only [LinearMap.ext_iff,LinearMap.comp_apply,LinearMap.zero_apply,square_at hm,neg_eq_zero]

theorem chain_at (hf : Parity g h 0 f) (m : List A → Letters k A)
    (r : List B → Letters k B) (x : Words k A) :
    expand f (rightBar g (adjust g m) x) = rightBar h (adjust h r) (expand f x) ↔
    expand f (insertionBar g m (parity g x)) = insertionBar h r (expand f (parity g x)) := by
  rw [right_adjust,right_adjust,expand_sign hf,map_neg,neg_inj]

theorem chain (hf : Parity g h 0 f) :
    (expand f).comp (rightBar g (adjust g m)) = (rightBar h (adjust h r)).comp (expand f) ↔
    (expand f).comp (insertionBar g m) = (insertionBar h r).comp (expand f) := by
  simp only [LinearMap.ext_iff,LinearMap.comp_apply,chain_at hf]
  constructor
  · intro e x
    simpa only [twice] using e (parity g x)
  · exact fun e x => e _

theorem unary_adjust (g : A → ℤ) (m : List A → Letters k A) (a : A) :
    koszulSign k (g a+1) • adjust g m [a] = m [a] := by
  rw [adjust,show degree g [a] = g a by simp [degree],add_comm 1,sign_smul_involutive]

theorem binary_adjust (g : A → ℤ) (m : List A → Letters k A) (a b : A) :
    koszulSign k (g b+1) • adjust g m [a,b] = koszulSign k (g a) • m [a,b] := by
  rw [adjust,show degree g [a,b] = g a + g b by simp [degree],smul_smul,← koszulSign_add]
  rw [show g b + 1 + (1 + (g a + g b)) = g a + 2 * (g b + 1) by ring,sign_even]

end Smith

#print axioms Smith.square
#print axioms Smith.chain
#print axioms Smith.unary_adjust
#print axioms Smith.binary_adjust
end HigherReconstruction.Characteristic.Unfold
