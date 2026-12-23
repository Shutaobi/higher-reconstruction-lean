import HigherReconstruction.HHAngularCFMatrixFormula
import HigherReconstruction.HHAngularCFRaw9
import HigherReconstruction.OddRoofCFSlotTheta

/-! The scalar of the original coloured term, with the two elementary
graded operators of CF (9) distinguished. The below-count sign of a θ hit
is already in the literal wedge; it is not charged in this scalar again. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation MvPolynomial
open PolyComparison.Flow PolyComparison
open scoped Classical
namespace NativePhysicalTau31
variable {b m : ℕ} {I : Type}

/-- For none the source dual is odd and crosses its own coefficient.
For some the target derivative is odd and the intrinsic sign of τ is −1. -/
def cf9LocalParity31 (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e : Slot b m) : ℤ :=
  match c e with
  | none => before G c d e (.inl (G.src e)) + body G c d e (.inl (G.src e))
  | some _ => 1 + before G c d e (G.dst e)

private theorem cf9LocalMod31 (G : Graph b m) (c : Colour b m I)
    (d : Vertex b m → ℤ) (e : Slot b m) :
    operator G c d e ≡ cf9LocalParity31 G c d e [ZMOD 2] := by
  change (operator G c d e) % 2 = (cf9LocalParity31 G c d e) % 2
  cases he : c e <;> simp only [operator, dual, cf9LocalParity31, he, axisDegree] <;> omega

def cf9PaperExponent31 (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ) : ℤ :=
  ((∑ i, originalDegree G c d i) - 1) * (m : ℤ) + (∑ e, cf9LocalParity31 G c d e)
    - exchanges b m

private theorem cf9SameSign31 {k : Type} [Field k] (G : Graph b m) (c : Colour b m I)
    (d : Vertex b m → ℤ) (p : ℤ) :
    Weight.χ k (p + Unsuspend.tensorExponent G c d) = Weight.χ k (p + cf9PaperExponent31 G c d) := by
  apply Weight.sign_congr
  have hs := sumMod (operator G c d) (cf9LocalParity31 G c d) (cf9LocalMod31 G c d)
  change (∑ e, operator G c d e) % 2 = (∑ e, cf9LocalParity31 G c d e) % 2 at hs
  unfold Unsuspend.tensorExponent cf9PaperExponent31
  change _ % 2 = _ % 2
  omega

/-- This is an original valid Index, its actual oriented mass, its original
reverse-arrival flags, the very same Euler profile, and its full exterior value. -/
theorem original_coloured_CF9_tau31 {K k : Type} [Field K] [LinearOrder K] [Field k]
    [CharZero k] [Fintype I] [DecidableEq I] (o : Weight.Labels I) (P : Palette k I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (v : Measure K k b m)
    (q : Index (profile j) m) :
    let G := frame q.val.1
    let c := q.val.2
    Unsuspend.term9 o P j w v q.val.1 c =
      (v.weight G * ((Fintype.card (Choices G c) : k) *
        Weight.χ k (eulerMove o (profile j) + cf9PaperExponent31 G c (exactDegree P j w)))) •
        Laurent.wedge P (fun t => (arrival G t).map fun e => (flag (c e)).hit k)
          (vertices b m) (sample o j w) := by
  dsimp only [Unsuspend.term9]
  rw [cf9SameSign31]

#print axioms original_coloured_CF9_tau31
end NativePhysicalTau31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end
