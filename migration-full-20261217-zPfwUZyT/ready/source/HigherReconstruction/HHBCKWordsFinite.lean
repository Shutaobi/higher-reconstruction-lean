import HigherReconstruction.PeifferIdempotent
import Mathlib.RingTheory.TensorProduct.Finite

/-! §5.3, lines 2315–2318. For an algebra finite over a central
noetherian base, the first negative piece is finite for elementary
reasons, before any application of AR, Matlis or local duality.
The tensor product over the base is used only *after* taking the
degree −2 boundary quotient of the k-word model. -/
noncomputable section
namespace HigherReconstruction.IdempotentWords
open scoped TensorProduct
universe u
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (X : IdempotentWords k Λ)
  (T : Type u) [CommRing T] [Algebra T Λ]

def coeffAction : Module T X.D where
  smul t d := X.fragment.quotientAction.L (algebraMap T Λ t) d
  one_smul d := by
    change X.fragment.quotientAction.L (algebraMap T Λ 1) d = d
    rw [map_one]
    exact X.fragment.extension.leftOne d
  mul_smul t u d := by
    change X.fragment.quotientAction.L (algebraMap T Λ (t*u)) d =
      X.fragment.quotientAction.L (algebraMap T Λ t)
        (X.fragment.quotientAction.L (algebraMap T Λ u) d)
    rw [map_mul,X.fragment.quotientAction.ll]
  smul_zero t := map_zero (X.fragment.quotientAction.L (algebraMap T Λ t))
  smul_add t x y := map_add (X.fragment.quotientAction.L (algebraMap T Λ t)) x y
  zero_smul d := by
    change X.fragment.quotientAction.L (algebraMap T Λ 0) d = 0
    rw [map_zero,map_zero,AddMonoidHom.zero_apply]
  add_smul t u d := by
    change X.fragment.quotientAction.L (algebraMap T Λ (t+u)) d =
      X.fragment.quotientAction.L (algebraMap T Λ t) d +
      X.fragment.quotientAction.L (algebraMap T Λ u) d
    rw [map_add,map_add,AddMonoidHom.add_apply]

theorem coeff_word (t : T) (x y : Λ) :
    letI := X.coeffAction T
    X.π (X.word (t • x) y) = t • X.π (X.word x y) := by
  letI := X.coeffAction T
  change X.π (X.word (t • x) y) = X.π (X.l (algebraMap T Λ t) (X.word x y))
  rw [X.l_word,Algebra.smul_def]

/-- Slide the central coefficient past h by using the actual double-word
boundary relation with middle letter t e. No balancing of raw words
over T, and no flatness over T, is being assumed. -/
theorem slide_middle (t : T) (x y : Λ) :
    X.π (X.word (t • x) y) = X.π (X.word x (t • y)) := by
  let a : X.C := ⟨t • X.e, by
    constructor
    · change (t • X.e) * X.e = t • X.e
      rw [smul_mul_assoc,X.he]
    · change X.e * (t • X.e) = t • X.e
      rw [mul_smul_comm,X.he]⟩
  have h₁ : X.LC (X.cutL x) a = X.cutL (t • x) := by
    apply Subtype.ext
    change x * X.e * (t • X.e) = (t • x) * X.e
    rw [mul_smul_comm,mul_assoc,X.he,smul_mul_assoc]
  have h₂ : X.CR a (X.cutR y) = X.cutR (t • y) := by
    apply Subtype.ext
    change (t • X.e) * (X.e * y) = X.e * (t • y)
    rw [smul_mul_assoc,← mul_assoc,X.he,mul_smul_comm]
  have h := X.balance (X.cutL x) a (X.cutR y)
  rw [h₁,h₂] at h
  exact h

def basePair :
    letI := X.coeffAction T
    Λ →ₗ[T] Λ →ₗ[T] X.D := by
  letI := X.coeffAction T
  refine LinearMap.mk₂ T (fun x y => X.π (X.word x y)) ?_ (X.coeff_word T) ?_ ?_
  · intro x y z
    change X.π (X.word (x+y) z) = X.π (X.word x z) + X.π (X.word y z)
    rw [← X.xhy,← X.xhy,← X.xhy]
    simp only [map_add,LinearMap.add_apply]
  · intro x y z
    change X.π (X.word x (y+z)) = X.π (X.word x y) + X.π (X.word x z)
    rw [← X.xhy,← X.xhy,← X.xhy]
    simp only [map_add,LinearMap.add_apply]
  · intro t x y
    exact (X.slide_middle T t x y).symm.trans (X.coeff_word T t x y)

def baseCover :
    letI := X.coeffAction T
    Λ ⊗[T] Λ →ₗ[T] X.D := by
  letI := X.coeffAction T
  exact TensorProduct.lift (X.basePair T)

theorem baseCover_onto :
    letI := X.coeffAction T
    Function.Surjective (X.baseCover T) := by
  letI := X.coeffAction T
  intro d
  obtain ⟨u,rfl⟩ := X.fragment.π_surjective d
  refine X.span1 (fun v => ∃ z, X.baseCover T z = X.π v) ?_ ?_ ?_ u
  · exact ⟨0,by rw [map_zero,map_zero]⟩
  · exact fun x y _ _ => ⟨x ⊗ₜ[T] y,rfl⟩
  · rintro v w ⟨z,hz⟩ ⟨a,ha⟩
    exact ⟨z+a,by rw [map_add,hz,ha,map_add]⟩

def baseBoundary :
    letI := X.coeffAction T
    X.D →ₗ[T] Λ := by
  letI := X.coeffAction T
  exact { toFun := X.bd
          map_add' := X.bd.map_add
          map_smul' := by
            intro t d
            change X.bd (X.fragment.quotientAction.L (algebraMap T Λ t) d) = t • X.bd d
            rw [Algebra.smul_def]
            exact X.fragment.extension.left _ _ }

theorem finite_words [Module.Finite T Λ] :
    letI := X.coeffAction T
    Module.Finite T X.D := by
  letI := X.coeffAction T
  exact Module.Finite.of_surjective (X.baseCover T) (X.baseCover_onto T)

theorem finite_cycles [IsNoetherianRing T] [Module.Finite T Λ] :
    letI := X.coeffAction T
    Module.Finite T (LinearMap.ker (X.baseBoundary T)) := by
  letI := X.coeffAction T
  letI := X.finite_words T
  infer_instance

#print axioms coeffAction
#print axioms coeff_word
#print axioms slide_middle
#print axioms basePair
#print axioms baseCover_onto
#print axioms baseBoundary
#print axioms finite_words
#print axioms finite_cycles
end HigherReconstruction.IdempotentWords
end
