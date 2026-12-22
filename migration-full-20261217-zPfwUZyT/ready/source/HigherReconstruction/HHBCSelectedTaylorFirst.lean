import HigherReconstruction.OddRoofDRTaylorFirstRead

/-! The quasi-isomorphism used on this selected finite weight window is
represented by the first coefficient of the same canonical Taylor map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
open DiscChart
open HigherReconstruction.DiagonalTower (Chain Quasi)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open Homogeneous.Collector
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

theorem selected_canonical_first (hw : 1 < W)
    (s : Seven (augment (Configuration.raw A o P)) o) :
    ∃ f : Chain (source k I W 1) (target P .even (W:ℤ) 1),
      Quasi f ∧ ∀ (p : ℤ) (x : Weight.space k I W (p+1) 1),
        (f.app p x).val =
          core (TaylorCanonicalCut.F ((Cubic.selected A o P).flow hw) 1 1
            (TaylorFirstRead.input p x)).val := by
  let T := (Cubic.selected A o P).flow hw
  have h : Swap T := (swap_iff T).mpr (selected_dg A o P hw s).symmetric
  obtain ⟨f,hf,e⟩ := selected_signed A o P hw (r:=1) le_rfl
  exact ⟨f,hf,fun p x => (e p x).1.trans (TaylorFirstRead.canonical_first_eval T h p x).symm⟩

#print axioms selected_canonical_first
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift
end
