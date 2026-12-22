import HigherReconstruction.DiagonalStrictSquare

/-! # Eliminate the splitting hypothesis for strict dg inclusions with acyclic quotient -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
open DiagonalBar
open BarArrow
variable {D : RawDG k g} {E : RawDG k h} {n : ℕ}
namespace StrictDG
variable (f : StrictDG D E)

theorem splitting (hi : Function.Injective f.f) (he : f.RelativeExact) :
    Nonempty f.Splitting := by
  obtain ⟨J⟩ := f.exists_inverse
  obtain ⟨g',hg⟩ := f.f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let G := g'.comp (J.Q.comp J.Q)
  let K := -(J.R + J.R.comp J.Q)
  have eG (x : L k B) : f.f (G x) = J.Q (J.Q x) := by
    obtain ⟨a,ha⟩ := J.square he x
    change f.f (g' (J.Q (J.Q x))) = _
    rw [← ha]
    exact congrArg f.f (LinearMap.congr_fun hg a)
  have eK (x : L k B) : K x = -(J.R x + J.R (J.Q x)) := rfl
  refine ⟨⟨G,K,?_,?_,?_,?_,?_⟩⟩
  · intro p x hx
    apply f.reflect_grade hi
    rw [eG]
    exact J.gradeQ (J.gradeQ hx)
  · intro p x hx
    rw [eK]
    exact neg_grade (add_grade (J.grade hx) (J.grade (J.gradeQ hx)))
  · intro x
    apply hi
    rw [eG,J.fixed,J.fixed]
  · intro x
    rw [eK,J.fixed,J.vanish,add_zero,neg_zero]
  · intro x
    rw [eG,eK,eK,map_neg,map_add,← J.chain,J.eqQ (J.Q x)]
    have h : J.Q x = x - E.d (J.R x) - J.R (E.d x) := J.eqQ x
    conv_rhs => lhs; lhs; lhs; rw [h]
    abel

def contract (hi : Function.Injective f.f) (he : f.RelativeExact) :
    BarArrow.Contraction f.arrow := (Classical.choice (f.splitting hi he)).contraction

#print axioms splitting
#print axioms contract
end StrictDG
end HigherReconstruction.Characteristic
end
