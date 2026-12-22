import HigherReconstruction.HRFormsComposed
import HigherReconstruction.HRFormsTag
import HigherReconstruction.HRFormsVisible
import HigherReconstruction.OddRoofDRAngularCertificate

/-! Fixed chart, fixed shifted morphism, fixed polynomial Ωₙ action.
Each source and target MC locus is the compatible family at *all* cuts.
No weak equivalence or existence of a homotopy is used here. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
namespace Stage
namespace Shift.DR.FixedRoof
variable {M : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

open Shift.Homogeneous.Simplex
open Simplicial

open HigherReconstruction.HRForms
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {A : Star.Analytic K k}


/-- A polynomial-forms check on the same series and the same cut.
In particular this does not ask for a new Taylor action on the MC set. -/
structure TensorTest (T : Series P W) (hs : Swap T) (hc : Core T o) : Prop where
  gradedForms : ∀ n : ℕ, DirectSum.IsInternal (HRForms.piece k n)
  source : ∀ (n : ℕ) (x : (polyOps k o W).Zero n),
    (polyOps k o W).MC x ↔ ∀ m,
      (polyOps k o W).cutSolution (((polyOps k o W).completed n x).val m)
  target : ∀ (n : ℕ) (x : (hochOps P W).Zero n),
    (hochOps P W).MC x ↔ ∀ m,
      (hochOps P W).cutSolution (((hochOps P W).completed n x).val m)
  scalar : ∀ (n : ℕ) (x : (polyMC k o W).obj n) (m : ℕ),
    (hochOps P W).showCut
      (((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m) =
    layerFormula o T (((polyOps k o W).completed n x.val).val m)
  allInputs : ∀ (n m j : ℕ) (x : (polyOps k o W).Zero n) (v : Fin j → ZeroSeed k I W n),
    Pieces.Matches o x m n v →
      (hochOps P W).showCut (((hochOps P W).completed n (onForms o T x)).val m) =
        Pieces.readTable T hs v m
  canonical : ∀ (n : ℕ) (x : (polyMC k o W).obj n) (m : ℕ),
    ∃ l : ℕ, ∃ v : Fin l → ZeroSeed k I W n,
      Pieces.Matches o x.val m n v ∧ ∀ z : (hochOps P W).SectionAt n m,
        (hochOps P W).showCut z = Pieces.readTable T hs v m ↔
          z = ((hochOps P W).completed n ((mcMap o T hs hc).app n x).val).val m

theorem tensor_test (T : Series P W) (hs : Swap T) (hc : Core T o) :
    TensorTest T hs hc where
  gradedForms := HRForms.grading k
  source _ x := Ops.completed_iff _ x
  target _ x := Ops.completed_iff _ x
  scalar _ x m := mc_cut o T hs hc x m
  allInputs _ _ _ x v := Pieces.read_complete o T hs v x
  canonical _ x m := Pieces.read_exists o T hs hc x m

/-- The only arrow interface is the actual normalized angular one. The
underlying square, Taylor chain, signed permutation readback, filtered
estimates and quasi-isomorphism on each tail are in the same certificate. -/
theorem actual_test (hw : 1 < W) (s : Seven (augment (Configuration.raw A o P)) o) :
    ∃ c : AngularCertificate A o P hw,
      TensorTest ((Cubic.selected A o P).flow hw) c.swap c.core := by
  let c := angular_certificate A o P hw s
  exact ⟨c, tensor_test ((Cubic.selected A o P).flow hw) c.swap c.core⟩

/-- The A.5 input chooses the actual normalized angular certificate;
there is no second symmetry, chain or filtration assumption. -/
theorem tensor_test_A5 (hw : 1 < W) (a : Configuration.A5 A o P) :
    TensorTest ((Cubic.selected A o P).flow hw)
      (angular_certificate_A5 A o P hw a).swap
      (angular_certificate_A5 A o P hw a).core :=
  tensor_test ((Cubic.selected A o P).flow hw)
    (angular_certificate_A5 A o P hw a).swap
    (angular_certificate_A5 A o P hw a).core

/-- The literal map constructed before the external theorem, identified
in all simplex dimensions and weights at once, not only at zero-simplices. -/
theorem selected_mc_read (hw : 1 < W) (a : Configuration.A5 A o P)
    (n m : ℕ) (x : (polyMC k o W).obj n) :
    ∃ l : ℕ, ∃ v : Fin l → ZeroSeed k I W n,
      Pieces.Matches o x.val m n v ∧ ∀ z : (hochOps P W).SectionAt n m,
        (hochOps P W).showCut z =
          Pieces.readTable ((Cubic.selected A o P).flow hw)
            (angular_certificate_A5 A o P hw a).swap v m ↔
          z = ((hochOps P W).completed n
            ((angularMC A o P hw ((seven_iff_A5 A o P).mpr a)).app n x).val).val m :=
  (tensor_test_A5 hw a).canonical n x m

#print axioms tensor_test_A5
#print axioms selected_mc_read
#print axioms tensor_test
#print axioms actual_test
end Shift.DR.FixedRoof
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
