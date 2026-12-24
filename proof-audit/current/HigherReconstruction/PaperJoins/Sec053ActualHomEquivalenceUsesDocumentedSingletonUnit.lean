import HigherReconstruction.PaperJoins.Sec053LiteralSignedOneObjectHomEquivTaylor
import HigherReconstruction.PaperJoins.Sec053OriginalSingletonClassFromDocumentedOneObject
import HigherReconstruction.PaperJoins.Sec043OriginalFiveCriteria

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open OneObjectSourceSlot

variable {k J R : Type} [Field k] [Ring R] [Algebra k R]
variable (M : Model k J R) (hm : ∀ a, M.m [a] = 0)

/-- Equality on the full space of original unary letters, without an
independent identification of cohomology or of the unit. -/
theorem signedUnitReadAllSingleLetters53 (x : Letters k J) :
    (signedOnePointUnit53 M hm).val (letter x) =
      Finsupp.linearCombination k (physicalOne53 M hm) x := by
  let U := signedOnePointSource53 M hm
  let eta := (signedOnePointUnit53 M hm).val
  have e : eta.comp (letter : Letters k J →ₗ[k] Words k J) =
      Finsupp.linearCombination k (physicalOne53 M hm) := by
    apply Finsupp.lhom_ext
    intro a c
    change eta (letter (Finsupp.single a c)) =
      (Finsupp.linearCombination k (physicalOne53 M hm)) (Finsupp.single a c)
    rw [letter_single, map_smul]
    calc
      c • eta (word [a]) = c • physicalOne53 M hm a := by
        apply congrArg (fun z : U.T => c • z)
        exact chosenGenerator_positive53 M hm [a] (List.cons_ne_nil _ _)
          (.cons (a:=a) rfl rfl (.nil PUnit.unit))
      _ = _ := (Finsupp.linearCombination_single k (v := physicalOne53 M hm) c a).symm
  exact LinearMap.congr_fun e x

/-- The very same Taylor unit used by the ordinary Hom equivalence has,
on every homogeneous vector, the actual documented singleton cohomology
class on the signed quotient. -/
theorem signedUnitClass_isDocumentedSingleton53 (q : ℤ) (x : Top k M.g q) :
    classes (signedOnePointUnit53 M hm).property hm q x =
      nativeSingletonClass53 M hm q x := by
  let U := signedOnePointSource53 M hm
  apply congrArg ((At.boundaries U.W U.d (q+1)).mkQ)
  apply Subtype.ext
  exact signedUnitReadAllSingleLetters53 M hm (out k M.g q x)

/-- Only COS Proposition 3.5 for the named unary inclusion at this one
ordered object pair is external. The ordinary Hom equivalence and its
word-level mate were constructed on the very same literal quotient. -/
theorem signedOrdinaryCOS35FromDocumentedUnit53 (lit : LiteratureAtThePoint53 M hm) :
    OriginalZeroIngress.originalCOS35At43 M hm := by
  refine ⟨signedOnePointSource53 M hm, signedOnePointUnit53 M hm,
    signedActualStrictEquivTaylor53 M hm, signedActualStrictEquiv_word53 M hm, ?_⟩
  intro q
  have h : (fun x : Top k M.g q => classes (signedOnePointUnit53 M hm).property hm q x) =
      (fun x : Top k M.g q => nativeSingletonClass53 M hm q x) :=
    funext (signedUnitClass_isDocumentedSingleton53 M hm q)
  exact (congrArg (fun f => Function.Bijective f) h).mpr
    (nativeSingletonClass_bijective53 M hm lit q)

#print axioms signedUnitClass_isDocumentedSingleton53
#print axioms signedOrdinaryCOS35FromDocumentedUnit53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
