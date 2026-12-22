import HigherReconstruction.HHReversal
import Mathlib.Algebra.Algebra.Opposite

/-!
# The actual opposite model in the suspended sign convention

The opposite's Taylor coefficients are minus the reversal sign times the
coefficient on reversed inputs. This keeps the differential and strict unit
unchanged, and gives the reversed ordinary product on H⁰. We derive the
A-infinity equation by conjugating the original square-zero bar differential.
-/
namespace HigherReconstruction.HHArityCone.Opposite
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap MulOpposite
noncomputable section
variable {k A R : Type*} [Field k] [Ring R] [Algebra k R]

theorem sign_single (g : A → ℤ) (a : A) : sign k g [a] = -1 := by
  simp [sign,exponent,degree,koszulSign]

theorem sign_pairL (g : A → ℤ) (a b : A) (h : g a = -1) :
    sign k g [a,b] = koszulSign k (g b) := by
  rw [sign_cons _ _ _ h, sign_single, mul_neg_one, neg_neg]
  simp [degree]

theorem sign_pairR (g : A → ℤ) (a b : A) (h : g b = -1) :
    sign k g [a,b] = koszulSign k (g a) := by
  change sign k g ([a]++[b]) = _
  rw [sign_snoc _ _ _ h, sign_single, mul_neg_one, neg_neg]
  simp [degree]

theorem op_unary (g : A → ℤ) (m : List A → Letters k A) (a : A) :
    opOps g m [a] = m [a] := by
  rw [opOps, sign_single, List.reverse_singleton, neg_one_smul, neg_neg]

variable (M : Model k A R)

theorem rev_b (x : Words k A) :
    rev k M.g (insertionBar M.g (opOps M.g M.m) x) = M.b (rev k M.g x) :=
  LinearMap.congr_fun (rev_bar M.g M.m M.grade) x

def model : Model k A Rᵐᵒᵖ where
  g := M.g
  u := M.u
  m := opOps M.g M.m
  proj := (opLinearEquiv k).toLinearMap.comp M.proj
  nonpos := M.nonpos
  grade := by
    intro w hw a ha
    have mem : a ∈ (M.m w.reverse).support := by
      rw [Finsupp.mem_support_iff] at *
      intro h
      simp [opOps,h] at ha
    simpa only [degree_reverse] using M.grade w.reverse (by simpa using hw) a mem
  unitGrade := M.unitGrade
  unitUnary := (op_unary _ _ _).trans M.unitUnary
  unitLeft := by
    intro a
    rw [opOps,sign_pairL _ _ _ M.unitGrade, show [M.u,a].reverse = [a,M.u] from rfl,
      M.unitRight,sign_smul_involutive]
  unitRight := by
    intro a
    rw [opOps,sign_pairR _ _ _ M.unitGrade, show [a,M.u].reverse = [M.u,a] from rfl,
      M.unitLeft,smul_neg,neg_neg]
  unitHigher := by
    intro w hu hl
    rw [opOps,M.unitHigher w.reverse (by simpa using hu) (by simpa using hl),smul_zero,neg_zero]
  projUnit := by
    change op (M.proj (Finsupp.single M.u 1)) = 1
    rw [M.projUnit,op_one]
  projGrade := by
    intro a ha
    rw [LinearMap.comp_apply, M.projGrade a ha, map_zero]
  projUnary := by
    intro a
    rw [LinearMap.comp_apply, op_unary, M.projUnary, map_zero]
  projPair := by
    intro a b ha hb
    change op (M.proj (opOps M.g M.m [a,b])) =
      -(op (M.proj (Finsupp.single a 1)) * op (M.proj (Finsupp.single b 1)))
    rw [opOps, sign_pairL _ _ _ ha, hb, sign_neg_one, neg_one_smul, neg_neg,
      show [a,b].reverse = [b,a] from rfl, M.projPair b a hb ha, op_neg, op_mul]
  square := by
    apply LinearMap.ext
    intro x
    apply (Function.LeftInverse.injective (show Function.LeftInverse (rev k M.g)
      (rev k M.g) from rev_twice M.g))
    rw [LinearMap.comp_apply, rev_b, rev_b, LinearMap.zero_apply, map_zero]
    exact LinearMap.congr_fun M.square _

theorem op_proj (x : Letters k A) : (model M).proj x = op (M.proj x) := rfl
theorem op_b (x : Words k A) : rev k M.g ((model M).b x) = M.b (rev k M.g x) := rev_b M x

/-- Cochain signs are not the unsigned reversal: for ordinary degree-zero
inputs (all suspended degrees -1), a single input contributes a minus. -/
theorem rev_single (a : A) : rev k M.g (word [a]) = -word [a] := by
  rw [rev_word,sign_single, List.reverse_singleton,neg_one_smul]

theorem reverse_pair (a b : A) (ha : M.g a = -1) (hb : M.g b = -1) :
    rev k M.g (word [a,b]) = -word [b,a] := by
  rw [rev_word,sign_pairL _ _ _ ha,hb,sign_neg_one,neg_one_smul]; rfl

end
end HigherReconstruction.HHArityCone.Opposite
