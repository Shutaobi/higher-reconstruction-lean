import HigherReconstruction.HHBarMonoPalette

/-! Encode the original palette element by its original chosen word,
with the exact length as dependent index. A length bound is supplied
separately; injectivity does not use any finiteness of the palette. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def printedCFFirstPaletteBoundedWord31 (N : ℕ)
    (h : ∀ a : P.S, (P.repr a).length ≤ N) (a : P.S) :
    Σ m : Fin (N+1), Fin m.val → I :=
  ⟨⟨(P.repr a).length,Nat.lt_succ_of_le (h a)⟩,(P.repr a).get⟩

theorem printedCFFirstPaletteBoundedWord_injective31 [CharZero k] (N : ℕ)
    (h : ∀ a : P.S, (P.repr a).length ≤ N) :
    Function.Injective (printedCFFirstPaletteBoundedWord31 P N h) := by
  intro a b e
  have ew := congrArg (fun w : (Σ m : Fin (N+1), Fin m.val → I) => List.ofFn w.2) e
  change List.ofFn (P.repr a).get = List.ofFn (P.repr b).get at ew
  have hword : P.repr a = P.repr b := by simpa only [List.ofFn_get] using ew
  apply Subtype.ext
  exact (P.word_eq a).symm.trans
    ((congrArg (fun w : List I => wedge k w) hword).trans (P.word_eq b))

#print axioms printedCFFirstPaletteBoundedWord_injective31
end HigherReconstruction.ContactFormal.HKR.CF
