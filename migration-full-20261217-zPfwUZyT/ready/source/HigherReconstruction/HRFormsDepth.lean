import HigherReconstruction.HRFormsCompleted
import HigherReconstruction.HRFormsFiltered

/-! The source splitting, filtration additivity and high-arity cutoff
are proved for the actual series. Then specialize to the angular data. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m b n l : ℕ}
variable (T : Series P W) (p e : Fin r → ℤ) (h : 0<r)

theorem coded_split : (coded T p h).SplitSource := by
  intro i a b hm
  refine ⟨(Weight.window k I W (p i+1) b).comp (rep k I W (p i+1) a),fun y => ?_⟩
  change Weight.drop hm (Weight.window k I W (p i+1) b (rep k I W (p i+1) a y)) = y
  rw [Weight.drop_window,window_rep]

#print axioms coded_split

theorem coded_filtered : (coded T p h).Filtered := by
  intro b a ha x hx bound
  let v : ∀ i, Slots k I W p b i := x
  have hv : ∀ i, Weight.drop (ha i) (v i) = 0 := hx
  change win T p h b v = 0
  apply deeper T p h (fun i => rep k I W (p i+1) b (v i)) (fun i => (a i:ℤ)+1)
  · intro i; omega
  · intro i
    change rep k I W (p i+1) b (v i) ∈ Weight.layer k I W (p i+1) (a i)
    rw [Weight.window_ker,LinearMap.mem_ker,← Weight.drop_window (ha i),window_rep,hv]
  · have he : ((∑ i, (a i+1) : ℕ):ℤ) = ∑ i, ((a i:ℤ)+1) := by simp
    omega

#print axioms coded_filtered

theorem coded_high : ∀ m < r, ∀ y, (coded T p h).raw m y = 0 :=
  fun m hm y => high_arity T p h hm (fun i => rep k I W (p i+1) m (y i))

#print axioms coded_high

/-! In particular the actual map, not merely some map of completed
modules, has additive depth and commutes with all simplex pullbacks. -/
theorem completed_depth (x : ∀ i, (coded T p h).Inputs e n i) (a : Fin r → ℕ)
    (hx : ∀ i, (x i).val (a i) = 0) (bound : b < ∑ i, (a i+1)) :
    ((coded T p h).complete p e n x).val b = 0 :=
  (coded T p h).complete_depth p e (coded_split T p h) (coded_filtered T p h) x a hx bound

#print axioms completed_depth

theorem completed_vanish (hm : m<r) (x : ∀ i, (coded T p h).Inputs e n i) :
    ((coded T p h).complete p e n x).val m = 0 :=
  (coded T p h).complete_high p e hm (coded_high T p h) x

#print axioms completed_vanish

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable [CharZero k] {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

theorem completed_angular (θ : Fin (l+1) → Fin (n+1)) :
    let U := (Cubic.selected A o P).flow hw
    let F := coded U p h
    ∀ x : ∀ i, F.Inputs e n i,
    changeForm F.target.G F.target.down (pull k θ).toLinearMap (F.complete p e n x) =
      F.complete p e l (fun i => changeForm (U:=↥(piece k n (e i))) (V:=↥(piece k l (e i))) (F.source i).G (F.source i).down
        (pullPiece k θ (e i)) (x i)) ∧
    (∀ m < r, (F.complete p e n x).val m = 0) ∧
    (∀ (a : Fin r → ℕ) (b : ℕ), (∀ i, (x i).val (a i) = 0) →
      b < ∑ i, (a i+1) → (F.complete p e n x).val b = 0) := by
  intro U F x
  exact ⟨F.complete_pull p e θ x,fun _ hm => completed_vanish U p e h hm x,
    fun a _ hx bound => completed_depth U p e h x a hx bound⟩

#print axioms completed_angular
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
