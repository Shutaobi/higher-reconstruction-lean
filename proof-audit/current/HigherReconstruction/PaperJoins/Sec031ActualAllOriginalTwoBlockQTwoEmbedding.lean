import HigherReconstruction.PaperJoins.Sec031GenuineOddQTwoVanishesEntirelyOnEveryEvenWord
import HigherReconstruction.HHAngularCFDictionary
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow


/-- The original signed rows restrict to the *same* complete signed
TaylorAt at every source tensor, not merely to an isomorphic HKR object. -/
theorem original_all_signed_rows_restrict_to_same_sorted_CF_TaylorAt31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I)) :
    restrict P (Unsuspend.move (wt true P.g) (physicalOddCF31 A o P X))=TaylorAt A o P X := by
  have e : Unsuspend.undo (Unsuspend.component A o P)=TaylorAt A o P := by
    rw [←Unsuspend.undo_taylor A o P,Unsuspend.move_cancel]
  exact (Taylor.determined P (native_signed_CF_actual_even_embedding31 A o P X)).trans (congrFun e X)

private theorem move_every_embedded_word31 (P : Palette k I) {u v : Arrays P}
    (h : rel twice zeroQ 0 u v) :
    rel twice zeroQ 0 (Unsuspend.move (Unsuspend.susp P) u) (Unsuspend.move (wt true P.g) v) := by
  intro w
  have e := h w
  have z : koszulSign k (0:ℤ)=1 := rfl
  rw [deg_zero,zero_add,z,one_smul] at e ⊢
  change push twice zeroQ (koszulSign k (Unsuspend.twist (Unsuspend.susp P) w) • u w) =
    koszulSign k (Unsuspend.twist (wt true P.g) (w.map twice)) • v (w.map twice)
  rw [map_smul,actual_twice_twist31,e]

private theorem move_twice_native31 {S : Type} (g : S→ℤ) (x : Taylor.Co k S) :
    Unsuspend.move g (Unsuspend.move g x)=x := Unsuspend.shunt_twice g x

/-- Actual ordinary signed Q₂ with the *two arbitrary actual source lists*
as its entries, evaluated on all doubled ground words. This includes both
nonempty blocks, not just a singleton bracket with multiplication. -/
theorem original_all_two_source_blocks_embed_Qtwo31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (X Y : List (Weight.Key I)) :
    rel twice zeroQ 0
      (Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index X) (Grid.index Y)
        (Unsuspend.component A o P X) (Unsuspend.component A o P Y))
      (Unsuspend.Q₂ (wt true P.g) (Grid.index X) (Grid.index Y)
        (physicalOddCF31 A o P X) (physicalOddCF31 A o P Y)) := by
  have evenG (T : List (Weight.Key I)) :
      HigherReconstruction.Characteristic.ArrayGraded (Unsuspend.susp P) (Grid.index T)
        (Unsuspend.component A o P T) := by
    rw [←Unsuspend.undo_taylor A o P]
    exact Unsuspend.shunt_graded (Unsuspend.susp P) (Grid.index T) _
      (Unsuspend.taylor_typed A o P T)
  let f0 := Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index X) (Grid.index Y)
    (Unsuspend.component A o P X) (Unsuspend.component A o P Y)
  let f1 := Unsuspend.Q₂ (wt true P.g) (Grid.index X) (Grid.index Y)
    (physicalOddCF31 A o P X) (physicalOddCF31 A o P Y)
  have signed : rel twice zeroQ 0 (Unsuspend.move (Unsuspend.susp P) f0)
      (Unsuspend.move (wt true P.g) f1) := by
    dsimp only [f0,f1]
    rw [Unsuspend.move_Q₂ (evenG X) (evenG Y),
      Unsuspend.move_Q₂ (original_physical_odd_all_graded31 A o P X)
        (original_physical_odd_all_graded31 A o P Y)]
    have br := (native_signed_CF_actual_even_embedding31 A o P X).brackets
      (native_signed_CF_actual_even_embedding31 A o P Y) (doubled_degree P.g) (Grid.index X) (Grid.index Y)
    simpa only [neg_smul] using br.smul (-Weight.χ k (Grid.index X-1))
  simpa only [move_twice_native31] using move_every_embedded_word31 P signed

/-- Coefficient by coefficient on the actual even ground subword for all
original unsuspended CF rows, including the empty row. -/
theorem original_all_ordinary_rows_embed31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I)) :
    rel twice zeroQ 0 (Unsuspend.component A o P X) (physicalOddCF31 A o P X) := by
  simpa only [move_twice_native31] using move_every_embedded_word31 P
    (native_signed_CF_actual_even_embedding31 A o P X)

#print axioms original_all_signed_rows_restrict_to_same_sorted_CF_TaylorAt31
#print axioms original_all_two_source_blocks_embed_Qtwo31
#print axioms original_all_ordinary_rows_embed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
