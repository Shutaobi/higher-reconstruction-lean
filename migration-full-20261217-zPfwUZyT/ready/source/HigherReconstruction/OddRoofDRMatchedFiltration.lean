import HigherReconstruction.OddRoofDRLiteralTaylorTails
import HigherReconstruction.OddRoofDRLiteralTaylorEvaluation

/-! Every estimate and every filtered quasi-isomorphism belongs to the
same selected full Taylor lift. The inverse-limit comparison and the
convergence of its repeated inputs are also on the literal endpoints. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart Homogeneous.Collector Homogeneous.Collector.TargetInvariant.SumLength
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open scoped TensorProduct Classical
set_option Elab.async false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)


open Finset Homogeneous
local notation "A₀" => Mixed.Grade k I W 1

structure MatchedFiltration (T : Series P W) : Prop where
  source : Weight.Filtered k o W
  target : FilteredLie P .even (W:ℤ)
  everyRead : EveryRead T o
  continuous : ∀ p (x y : Weight.Pos k I W (p+1)) (m : ℕ),
    (leftIso k I W p x).val m = (leftIso k I W p y).val m →
      (rightIso P .even W p (one T le_rfl p x)).val m =
        (rightIso P .even W p (one T le_rfl p y)).val m
  coefficient : ∀ (n : ℕ), 0<n → ∀ (d : Fin n → ℤ) (x : ∀ i, A₀ (d i)),
    readTaylor T d x = eval T (words d (fun _ => 1) x)
  filtered : ∀ (n : ℕ), 0<n → ∀ (d a : Fin n → ℤ) (x : ∀ i, A₀ (d i)),
    (∀ i, 1≤a i) → (∀ i, (x i).val ∈ Weight.space k I W (d i+1) (a i)) →
      readTaylor T d x ∈ tail P .even (W:ℤ) (∑ i, a i) ((∑ i, d i)+1)
  evaluation : ∀ (x : Weight.Pos k I W 1) (y : Arrays P),
    (∀ m : ℕ, y - ∑ n ∈ range m, tensorRow T x n ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1) ↔
      y = T.star x.val

theorem selected_filtration (hw : 1 < W) (s : Seven (augment (Configuration.raw A o P)) o) :
    MatchedFiltration o P ((Cubic.selected A o P).flow hw) := by
  let T := (Cubic.selected A o P).flow hw
  have hs : Swap T := (swap_iff T).mpr (selected_dg A o P hw s).symmetric
  exact ⟨Weight.actual k o W,filtered_lie P _ _,everyRead T o hs (selected_first A o P hw),
    fun _ => first_continuous T, fun _ hn => readTaylor_exact T hs hn,
    fun _ hn => readTaylor_filtered T hs hn,tensor_evaluation_unique T hs⟩

#print axioms selected_filtration
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
