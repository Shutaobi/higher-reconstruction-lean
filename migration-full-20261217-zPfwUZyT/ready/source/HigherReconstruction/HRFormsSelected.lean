import HigherReconstruction.HRFormsRows
import HigherReconstruction.OddRoofDRMultilinear

/-! Actual weighted angular Taylor rows after adjoining polynomial forms
on an arbitrary simplex.  The Lie and form inputs here are grouped tensors
in a fixed multidegree; the sign is the one for interlaced pure inputs. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace Simplex
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W n m r : ℕ}
variable (T : Series P W) (p e rate : Fin r → ℤ) (hr : ∀ i, 1 ≤ rate i)

abbrev Inputs (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p rate : Fin r → ℤ) :=
  ⨂[k] i, Piece k I W p rate i

def row (n : ℕ) :
    Inputs k I W p rate ⊗[k] FormTensor k n e →ₗ[k]
      ↥(tail P .even (W:ℤ) (∑ i, rate i) ((∑ i, p i)+1)) ⊗[k] Forms k n :=
  extend n p e (tensor T p rate hr)

def readRow (n : ℕ) :
    Inputs k I W p rate ⊗[k] FormTensor k n e →ₗ[k] Arrays P ⊗[k] Forms k n :=
  extend n p e (tensorRead T p rate hr)

theorem read_eq (z : Inputs k I W p rate ⊗[k] FormTensor k n e) :
    (tail P .even (W:ℤ) (∑ i, rate i) ((∑ i, p i)+1)).subtype.rTensor (Forms k n)
      (row T p e rate hr n z) = readRow T p e rate hr n z :=
  extend_post p e (tensor T p rate hr) (Submodule.subtype _) z

theorem row_pull (θ : Fin (m+1) → Fin (n+1))
    (z : Inputs k I W p rate ⊗[k] FormTensor k n e) :
    (pull k θ).toLinearMap.lTensor _ (row T p e rate hr n z) =
      row T p e rate hr m ((pullAll k θ e).lTensor _ z) :=
  extend_pull θ p e (tensor T p rate hr) z

theorem read_pure (x : ∀ i, Piece k I W p rate i) (a : ∀ i, piece k n (e i)) :
    readRow T p e rate hr n (PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k a) =
      HRForms.atom p e (eval T (words p rate x)) (fun i => (a i).val) := by
  rw [readRow,extend_pure,tensorRead_at]

theorem read_d (x : ∀ i, Piece k I W p rate i) (a : ∀ i, piece k n (e i)) :
    vertical k n (Arrays P) (∑ i, p i)
      (readRow T p e rate hr n (PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k a)) =
        ∑ i, Weight.χ k (HRForms.pre (p+e) i + p i) •
          HRForms.atom p (bump e i) (eval T (words p rate x)) (replaceD (fun j => (a j).val) i) := by
  rw [read_pure]
  simpa only [add_zero,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul] using
    atom_d p e 0 (eval T (words p rate x)) (fun j => (a j).val) (fun j => (a j).property)

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable [CharZero k] {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

/-- No newly selected comparison or polynomiality hypothesis. -/
theorem angular (θ : Fin (m+1) → Fin (n+1))
    (z : Inputs k I W p rate ⊗[k] FormTensor k n e)
    (x : ∀ i, Piece k I W p rate i) (a : ∀ i, piece k n (e i)) :
    let U := (Cubic.selected A o P).flow hw
    (pull k θ).toLinearMap.lTensor _ (row U p e rate hr n z) =
      row U p e rate hr m ((pullAll k θ e).lTensor _ z) ∧
    vertical k n (Arrays P) (∑ i, p i)
      (readRow U p e rate hr n (PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k a)) =
        ∑ i, Weight.χ k (HRForms.pre (p+e) i + p i) •
          HRForms.atom p (bump e i) (eval U (words p rate x)) (replaceD (fun j => (a j).val) i) := by
  intro U
  exact ⟨row_pull U p e rate hr θ z,read_d U p e rate hr x a⟩

#print axioms row
#print axioms read_eq
#print axioms row_pull
#print axioms read_pure
#print axioms read_d
#print axioms angular
end Simplex
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous
