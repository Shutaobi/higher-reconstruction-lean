import HigherReconstruction.HHAngularCFApplication
import HigherReconstruction.OddRoofGridTest
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow Finset
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {n W : ℕ}

private theorem true_mark_source_pair_length31 (X:Fin n→Weight.Key I) (q:Stokes.Ordered n) (z:Weight.Key I) :
    (z::Grid.sublist X (Stokes.mark q)ᶜ).length=n-1 := by
  have card : (Stokes.mark q).card=2 := by rw [←Stokes.order_card,Stokes.marked];rfl
  have h1 := q.val.1.isLt
  have h2 := q.val.2.isLt
  have lt : q.val.1.val<q.val.2.val := q.property
  rw [List.length_cons,Stokes.sublist_card,Finset.card_compl,Fintype.card_fin,card]
  omega

/-- The degree of the postcomposition is n−1 on the source differential, not n.
Every selected summand uses the identical bilinear source bracket and its
original support. No interchange of L_n with an odd target bracket occurs. -/
theorem all_original_two_source_cuts_under_their_correct_arity_lift31
    (F:ℕ→Module.End k (Arrays P)) (R S:Grid.Table P) (o:Weight.Labels I)
    (h:∀l:List (Weight.Key I),l≠[]→F l.length (R l)=S l)
    (X:Fin n→Weight.Key I) :
    F (n-1) (Stokes.source R o X)=Stokes.source S o X := by
  classical
  simp only [Stokes.source,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [←true_mark_source_pair_length31 X q z,h _ (by simp)]

/-- The source term of the completed selected even map, read on the ORIGINAL
admissible PBW input tuple, is exactly the unsigned-coderivation convention's
original Stokes source. No assumption on Ext, bracket compatibility of F, or
any bound on Laurent powers. -/
theorem original_typed_total_incoming_source31 [CharZero k]
    (hw:1<W) (R:Grid.Table P) (g:Grid.Certified W R) (o:Weight.Labels I)
    (X:Fin n→Weight.Key I) (good:∀i,1≤Weight.wt W (X i)) :
    (∑s:Finset (Fin n),koszul (fun i=>Grid.atom k (X i)) s • (Grid.series hw g).incoming o
      (PolyComparison.Flow.part (fun i=>Grid.atom k (X i)) s) (PolyComparison.Flow.part (fun i=>Grid.atom k (X i)) sᶜ)) =
      Stokes.source R o X := by
  rw [Stokes.source_eq,Motion.source_eq hw]
  unfold Grid.RHS
  apply Finset.sum_congr rfl
  intro s _
  rw [Grid.sub_part,Grid.sub_part,Grid.inside_read hw g o (Grid.sub_good good s) (Grid.sub_good good sᶜ)]

#print axioms all_original_two_source_cuts_under_their_correct_arity_lift31
#print axioms original_typed_total_incoming_source31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
