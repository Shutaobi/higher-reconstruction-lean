import HigherReconstruction.PaperJoins.Sec033ActualRelativeImageLocusAllDimensions
import HigherReconstruction.PaperJoins.Sec033ActualNativeRelativeSourceTargetWindows
import HigherReconstruction.PaperJoins.Sec031ActualAllSideStrictDROmegaLinesRecognition
import HigherReconstruction.PaperJoins.Sec033ActualPeriodBalancedArrayReynoldsRestriction

/-! The same native strict arrows, on every relative coefficient window
and every form degree. No reflectivity is claimed for the restriction:
it just transports paths in the forward direction. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
open scoped TensorProduct Classical
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}
set_option maxHeartbeats 1150000

theorem strictNative_relativeWindow33 (D : DRData P j l M R)
    (hR : ∀ x,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) x → PeriodBalanced33 (Characteristic.Unfold.factor l.parity) (R x))
    (p : ℤ) (m : ℕ) {x : Trunc P j M p m}
    (hx : x∈relativeTargetWindow33 P j M p m) :
    strictNativeTrunc31 D p m x∈relativeTargetWindow33 P l M p m := by
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  rw [strictNative_cut31]
  exact Submodule.mem_map.mpr ⟨strictNativePos31 D p u,hR u.val hu,rfl⟩

private theorem strictNative_relativeTensor33 (D : DRData P j l M R)
    (hR : ∀ x,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) x → PeriodBalanced33 (Characteristic.Unfold.factor l.parity) (R x))
    (p : ℤ) (m : ℕ) (U : Type) [AddCommGroup U] [Module k U] {x : Trunc P j M p m ⊗[k] U}
    (hx : x∈relativeTensorRange33 (U:=U) (relativeTargetWindow33 P j M p m)) :
    (strictNativeTrunc31 D p m).rTensor U x∈
      relativeTensorRange33 (U:=U) (relativeTargetWindow33 P l M p m) := by
  let T := ((strictNativeTrunc31 D p m).comp (relativeTargetWindow33 P j M p m).subtype).codRestrict
    (relativeTargetWindow33 P l M p m) (fun x=>strictNative_relativeWindow33 D hR p m x.property)
  obtain ⟨y,rfl⟩ := hx
  refine ⟨T.rTensor U y,?_⟩
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b => rfl

def actualRelativeStrictMCMap33 (D : DRData P j l M R)
    (hR : ∀ x,PeriodBalanced33 (Characteristic.Unfold.factor j.parity) x → PeriodBalanced33 (Characteristic.Unfold.factor l.parity) (R x)) :
    Map (actualRelativeTargetWindows33 P j M).imageLocus33
      (actualRelativeTargetWindows33 P l M).imageLocus33 where
  app n x := ⟨(actualSideStrictMCMap31 D).app n x.val,by
    intro a m
    change (strictNativeTrunc31 D (-(a:ℤ)+1) m).rTensor (piece k n a) ((x.val.val a).val m)∈_
    exact strictNative_relativeTensor33 D hR _ _ _ (x.property a m)⟩
  natural θ x := Subtype.ext ((actualSideStrictMCMap31 D).natural θ x.val)

def actualRelativeInclusionMCMap33 (P : Palette k I) (M : ℤ) :=
  actualRelativeStrictMCMap33 (inclusion_DR P M) (fun _ hx=>hx)

def actualRelativeLiteralMCMap33 (P : Palette k I) (M : ℤ) :=
  actualRelativeStrictMCMap33 (literal_DR P M) (fun _ hx=>periodBalanced_restrict33 P hx)

#print axioms strictNative_relativeWindow33
#print axioms actualRelativeStrictMCMap33
#print axioms actualRelativeInclusionMCMap33
#print axioms actualRelativeLiteralMCMap33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
