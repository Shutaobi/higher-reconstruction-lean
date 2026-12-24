import HigherReconstruction.PaperJoins.Sec031OriginalCompletedOddCFSevenDefectDetectedByAllNativeSourceAtoms
import HigherReconstruction.OddRoofDRSelected
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.DiscChart
open Finset Function
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {W : ℕ}

/-- In the actual completed uncurved complex the empty component is zero, not the
Clifford multiplication of the augmented Stokes chart. No nullary CF input is needed. -/
theorem original_completed_uncurved_odd_equation_at_empty_tuple31 (F:ℕ→Module.End k (Arrays P))
    (T:Series P W) (o:Weight.Labels I) (p:Fin 0→ℤ) (x:Fin 0→LP k I) :
    actualCompletedFixedDefect31 F T o p x=0 := by
  let a:=Probe.typed p x
  have l : List.ofFn a=[] := List.length_eq_zero_iff.mp (by simp)
  have g (s:Finset (Fin 0)) : part a s=[] := by
    change ((List.finRange 0).filter _).map a=[]
    rfl
  have post (s:Finset (Fin 0)) : actualLiftedFixedPostBlock31 F T p x s=0 := by
    change Weight.χ k (Probe.output p s-1) • br P .fixed (Probe.output p s) (Probe.output p sᶜ)
      (F s.card (T.U (part a s))) (F (sᶜ).card (T.U (part a sᶜ)))=0
    rw [g s,g sᶜ,T.zero,map_zero,map_zero,br,←bracketL_eval,map_zero]
    exact smul_zero _
  have pre (s:Finset (Fin 0)) : T.incoming o (part a s) (part a sᶜ)=0 := by
    rw [g s];rfl
  change (dAt P .fixed (Probe.output p univ) (F 0 (T.U (List.ofFn a)))+
      (2:k)⁻¹ • ∑s:Finset (Fin 0),koszul a s • actualLiftedFixedPostBlock31 F T p x s)-
      F (0-1) (∑s:Finset (Fin 0),koszul a s • T.incoming o (part a s) (part a sᶜ))=0
  simp only [l,T.zero,map_zero,post,pre,smul_zero,Finset.sum_const_zero,zero_add,sub_zero]

#print axioms original_completed_uncurved_odd_equation_at_empty_tuple31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
end
