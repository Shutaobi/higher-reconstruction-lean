import HigherReconstruction.OddRoofDRFormsPositive

/-! Completion at all weights and on the actual positive representative.
Both sides use the same all-degree tensor read, with the original Koszul
crossing on polynomial forms. This is not an extra MC assumption. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Collector.TargetInvariant.SumLength
open scoped TensorProduct
set_option Elab.async false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 145000

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W n r : ℕ}
variable (T : Series P W) (p e : Fin r → ℤ) (hs : Swap T) (h : 0<r)

theorem completed_pure_taylor (x : ∀ i, Full k I W p i) (a : ∀ i, piece k n (e i)) (m : ℕ) :
    let F := coded T p h
    (F.complete p e n (fun i => (F.source i).pureSection
      (fun b => Weight.window k I W (p i+1) b (x i)) (fun _ _ _ => rfl) (a i))).val m =
      HRForms.atom (B:=F.target.G m) p e
        ((layer P .even (W:ℤ) ((∑ i, p i)+1) m).mkQ (positiveRead T p hs h x))
        (fun i => (a i).val) := by
  intro F
  exact (completed_pure T p e h x a m).trans
    (congrArg (fun z : F.target.G m => HRForms.atom p e z (fun i => (a i).val))
      (outCut_read T p hs h m x))

#print axioms completed_pure_taylor
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
