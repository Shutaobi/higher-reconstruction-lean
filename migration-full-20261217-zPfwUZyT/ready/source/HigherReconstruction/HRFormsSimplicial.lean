import HigherReconstruction.HRFormsCompleted
import HigherReconstruction.OddRoofDRRecognition

/-! Actual simplicial operators and maps for the completed homogeneous
Taylor rows, in exactly the simplicial convention of DRRecognition. -/
noncomputable section
namespace HigherReconstruction.HRForms
variable {k : Type} [Field k] {m n l : ℕ}

theorem piece_id (k : Type) [Field k] (n : ℕ) (e : ℤ) :
    pullPiece k (id : Fin (n+1) → Fin (n+1)) e = LinearMap.id := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change pull k id z.val = z.val
  rw [pull_id]; rfl

theorem piece_comp (k : Type) [Field k] (u : Fin (l+1) → Fin (m+1))
    (v : Fin (m+1) → Fin (n+1)) (e : ℤ) :
    (pullPiece k u e).comp (pullPiece k v e) = pullPiece k (v ∘ u) e := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun (pull_comp k v u) z.val

#print axioms piece_id
#print axioms piece_comp
end HigherReconstruction.HRForms

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r : ℕ}

def simplicialInputs (V : Fin r → Tower k) (e : Fin r → ℤ) : SetData where
  obj n := ∀ i, (V i).Limit (piece k n (e i))
  pull {n m} u x i := changeForm (U:=↥(piece k m (e i))) (V:=↥(piece k n (e i)))
    (V i).G (V i).down (pullPiece k u (e i)) (x i)
  id := by
    intro n x
    funext i
    change changeForm (U:=↥(piece k n (e i))) (V:=↥(piece k n (e i))) (V i).G (V i).down
      (pullPiece k (id : Fin (n+1) → Fin (n+1)) (e i)) (x i) = x i
    rw [piece_id,changeForm_id]
  comp := by
    intro a b c u v x
    funext i
    rw [changeForm_comp,piece_comp]
    rfl

def simplicialOutputs (V : Tower k) : SetData where
  obj n := V.Limit (Forms k n)
  pull u x := changeForm V.G V.down (HRForms.pull k u).toLinearMap x
  id := by
    intro n x
    change changeForm V.G V.down
      (HRForms.pull k (id : Fin (n+1) → Fin (n+1))).toLinearMap x = x
    rw [pull_id]
    exact changeForm_id _ _ x
  comp u v x := changeForm_pull _ _ v u x

def simplicialRow (F : HRForms.Row k r) (p e : Fin r → ℤ) :
    Map (simplicialInputs F.source e) (simplicialOutputs F.target) where
  app n x := F.complete p e n x
  natural u x := F.complete_pull p e u x

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable [CharZero k] {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

def selectedRow (p e : Fin r → ℤ) (h : 0<r) :
    Map (simplicialInputs (fun i => vectors k I W (p i)) e)
      (simplicialOutputs (arrays P W (∑ i, p i))) :=
  simplicialRow (coded ((Cubic.selected A o P).flow hw) p h) p e

theorem selectedRow_at (p e : Fin r → ℤ) (h : 0<r) (n m : ℕ) :
    let F := coded ((Cubic.selected A o P).flow hw) p h
    ∀ x : ∀ i, F.Inputs e n i,
    ((selectedRow A o P hw p e h).app n x).val m =
      F.level p e m n (fun i => (x i).val m) := by
  intro F x
  rfl

#print axioms simplicialInputs
#print axioms simplicialOutputs
#print axioms simplicialRow
#print axioms selectedRow_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

