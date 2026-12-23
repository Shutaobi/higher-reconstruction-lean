import HigherReconstruction.PaperJoins.Sec031CFOriginalIntrinsicPolarizationPhysicalPropA5
import HigherReconstruction.PaperJoins.Sec031CFOriginalPreWrongDualOrder

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical BigOperators
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.FormalDiagonalHessian HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic HigherReconstruction.BarTriangular HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
open HigherReconstruction.BarCoderivation MvPolynomial PolyComparison
namespace Stokes.Configuration.Cross.Matrix.Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- Only the boundary-edge degree of the actual labelled (9) operation.
There is no hypothesis about a graph defect or any row of another order. -/
def PhysicalPolynomial7AtBoundaryOrder31 (mass : (b m : ℕ) → Top b m → k)
    (o : Weight.Labels I) (P : Palette k I) : Prop :=
  let R := measuredAtMass31 mass o P
  ∀ {n : ℕ}, 0 < n → ∀ X : Fin n → Weight.Key I, (∀ i, 0 ≤ (X i).r) →
    ∀ w : List (E P), (∀ x ∈ w, 0 ≤ x.2) →
      (∑ i, Geometry.order (X i)) = (w.length : ℤ) + 2 * (n : ℤ) - 3 →
      ∀ y : E P,
        ((targetRead R n (polarized k X) w) y ≠ 0 ∨ (sourceRead R o n (polarized k X) w) y ≠ 0) →
        (targetRead R n (polarized k X) w) y = (sourceRead R o n (polarized k X) w) y

theorem propositionA5_of_boundary_order_CF7_31 {K : Type} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (mass : (b m : ℕ) → Top b m → k)
    (hm : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = mass b m s)
    (o : Weight.Labels I) (P : Palette k I)
    (h7 : PhysicalPolynomial7AtBoundaryOrder31 mass o P) :
    Unsuspend.PropositionA5 A o P := by
  let L : SlotOrders := fun _ _ => frame
  have hmass : mass = fun b m (s : Top b m) => (A.volumes b m).weight (frame s) :=
    funext fun b => funext fun m => funext fun s => (hm b m s).symm
  have heval : measured A o P L =
      measuredAtMass31 (fun b m (s : Top b m) => (A.volumes b m).weight (frame s)) o P := by
    funext js
    cases js <;> rfl
  have he : measured A o P L = measuredAtMass31 mass o P :=
    heval.trans (congrArg (fun M => measuredAtMass31 M o P) hmass.symm)
  have hall : PhysicalPolynomial7OnMoments31 mass o P := by
    intro n hn X hx w hw y active
    by_cases boundary : (∑ i, Geometry.order (X i)) = (w.length : ℤ) + 2 * (n : ℤ) - 3
    · exact h7 hn X hx w hw boundary y active
    · have ht : targetRead (measured A o P L) n (polarized k X) w = 0 :=
        NativePolynomialPost31.original_targetRead_wrong_order31 A o P X w boundary
      have hs : sourceRead (measured A o P L) o n (polarized k X) w = 0 :=
        NativePolynomialPost31.original_sourceRead_wrong_order31 A o P X w boundary
      rw [he] at ht hs
      rw [ht, hs]
  intro n hn X hx w hw
  exact propositionA5_of_physical7OnMoments31 A mass hm o P (by
    intro m hpos Y hY v hv y active
    exact @hall m hpos Y hY v hv y active) (n := n) hn X hx w hw

#print axioms propositionA5_of_boundary_order_CF7_31
end Stokes.Configuration.Cross.Matrix.Intrinsic
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
