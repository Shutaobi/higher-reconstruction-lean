import HigherReconstruction.HRFormsHori
import HigherReconstruction.HRFormsVert
import HigherReconstruction.HRFormsMCModel

/-! The actual completed Ωₙ map preserves MC. The proof first gives
the stronger curvature chain rule for arbitrary, possibly non-MC, inputs.
No weak equivalence, external curvature assertion or homotopy lifting
property is an input to this calculation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000
open DR.Simplicial
variable [CharZero k] (o : Weight.Labels I) (T : Series P W)

theorem arity_full (hs : Swap T) (hc : Core T o)
    (x : (polyOps k o W).Zero n) (m f j : ℕ) :
    ArityIdentity o T x m f j := by
  obtain ⟨l,u,hu⟩ := Pieces.alphabet o x m f
  have a := Pieces.horizontal_equation o T hc x u hu le_rfl j
  have b := Pieces.vertical_equation T hs o x u hu le_rfl j
  dsimp only [ArityIdentity]
  rw [Ops.linearCut,LinearMap.add_apply,← a,← b]
  ac_rfl

theorem chain_rule (hs : Swap T) (hc : Core T o)
    (x : (polyOps k o W).Zero n) (m f : ℕ) :
    ((hochOps P W).curv (onForms o T x) f).val m =
      ∑ j ∈ Finset.range (2*m), (j.factorial:k)⁻¹ •
        derivative o T x m f j (errorTerms x m) :=
  chain_from_arities o T x m f (arity_full o T hs hc x m f)

theorem takes_forms (hs : Swap T) (hc : Core T o)
    (x : (polyOps k o W).Zero n) (hx : (polyOps k o W).MC x) :
    (hochOps P W).MC (onForms o T x) :=
  mc_from_arities o T x (arity_full o T hs hc x) hx

def mcMap (hs : Swap T) (hc : Core T o) : Map (polyMC k o W) (hochMC P W) where
  app _ x := ⟨onForms o T x.val,takes_forms o T hs hc x.val x.property⟩
  natural u x := Subtype.ext (onForms_pull o T u x.val)

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

def angularMC (s : Seven (augment (Configuration.raw A o P)) o) :
    Map (polyMC k o W) (hochMC P W) :=
  let G := (dg_iff _ _).mpr (selected_dg A o P hw s)
  mcMap o ((Cubic.selected A o P).flow hw) G.1 G.2

theorem angularMC_at (s : Seven (augment (Configuration.raw A o P)) o)
    (x : (polyMC k o W).obj n) (m : ℕ) :
    (hochOps P W).slice ((angularMC A o P hw s).app n x).val m =
      ∑ j ∈ Finset.range (2*m+2),
        Resum.divided k (coeff o ((Cubic.selected A o P).flow hw) x.val m) j :=
  slice_sum o ((Cubic.selected A o P).flow hw) x.val m

#print axioms arity_full
#print axioms chain_rule
#print axioms takes_forms
#print axioms angularMC
#print axioms angularMC_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
