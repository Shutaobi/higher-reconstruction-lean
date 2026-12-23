import HigherReconstruction.HHAngularCFMatrixFormula
import HigherReconstruction.OddRoofCFMatch

/-! Internal read of the full quadratic defect, NOT its vanishing: one selected
matrix table on both sides, all arities/words/output coordinates, actual binary
product at the empty aerial block. No Seven, geometric integral or new axiom. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.CFSource
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Read one directed CF source edge on the original ordinary inputs and
the physical output position, including the change from η to u ξᵤ. -/
def directedPhysicalRead31 (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (i j t : Key I) : k :=
  Weight.entry (rise t (Weight.eta t.s))
    (muTau o (deg i+1) (ordinary k o i) (ordinary k o j))

/-- Coefficient of *both* directions, with the unshifted sign AB of CF p. 29. -/
theorem original_B_two_directions31 (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (i j t : Key I) :
    B o k i j t = directedPhysicalRead31 k o i j t +
      Weight.χ k ((deg i+1)*(deg j+1)) * directedPhysicalRead31 k o j i t := by
  let L : LP k I →ₗ[k] k := Weight.entry (rise t (Weight.eta t.s))
  let x := muTau o (deg i+1) (ordinary k o i) (ordinary k o j)
  let y := muTau o (deg j+1) (ordinary k o j) (ordinary k o i)
  let c := Weight.χ k ((deg i+1)*(deg j+1))
  change L (x + c • y) = L x + c * L y
  exact (L.map_add x (c • y)).trans (congrArg (fun a : k => L x + a) (L.map_smul c y))

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.CFSource

namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion.Stokes.Configuration
open PolyComparison
open scoped BigOperators Classical

universe z
variable {K : Type z} [Field K] [LinearOrder K] {k I : Type}
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
local notation "M₉" => Cross.Matrix.matrixComponent A o P (fun _ _ => frame)

/-- Both sides use the SAME (9) family. This is strictly a coefficient
identity; only the external Q-map of that actual physical family proves zero. -/
theorem original_total_defect_two_directions31 {n : ℕ}
    (X : Fin n → Weight.Key I) (w : List (E P)) (z : E P) :
    (Unsuspend.post (Unsuspend.component A o P) X w) z -
        (Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X w) z =
      (((2:k)⁻¹ • Grid.Sym.orderedFaces X (fun a b =>
        koszulSign k (Grid.index a) •
          (Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b) (M₉ a) (M₉ b) -
           koszulSign k (Grid.index a * Grid.index b) •
             Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index a) (M₉ b) (M₉ a)))) w) z -
      ((∑ p : Ordered n, Weight.χ k (Stokes.exponent X p) •
        (∑ t ∈ Unsuspend.support (Grid.CFSource.B o k) (X p.val.1) (X p.val.2),
          (Grid.CFSource.directedPhysicalRead31 k o (X p.val.1) (X p.val.2) t +
           Weight.χ k ((Grid.deg (X p.val.1)+1)*(Grid.deg (X p.val.2)+1)) *
             Grid.CFSource.directedPhysicalRead31 k o (X p.val.2) (X p.val.1) t) •
              M₉ (t :: Grid.sublist X (mark p)ᶜ))) w) z := by
  classical
  have hm : M₉ = Unsuspend.component A o P :=
    Cross.Matrix.matrixComponent_eq A o P (fun _ _ => edges_frame)
  rw [← hm]
  simp only [Unsuspend.post,Unsuspend.pre,Unsuspend.Q₂,Unsuspend.gersten,
    Grid.CFSource.original_B_two_directions31]

#print axioms Grid.CFSource.original_B_two_directions31
#print axioms original_total_defect_two_directions31
end Motion.Stokes.Configuration
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
