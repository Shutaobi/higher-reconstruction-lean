import HigherReconstruction.HHAngularCFSingle

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

open Cubic Cubic.Flags
variable (P : Palette k I) (o : Weight.Labels I) (w : Fin m → E P)
  [LinearOrder K] (A : Star.Analytic K k)
abbrev SliceAt (b m : ℕ) := {s : Top b m // Eligible (frame s)}
def emit (s : SliceAt b m) : Admissible m := present s.property

theorem emit_inj : Function.Injective (emit (b:=b) (m:=m)) := by
  intro u v h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem exists_at (s : Admissible m) (h : s.1.val = b) :
    s ∈ Set.range (emit (b:=b)) := by
  rcases s with ⟨⟨i,hi⟩,t⟩
  change i=b at h
  subst i
  exact ⟨t,rfl⟩

theorem matched (j : Fin (b+1) → Key I)
    (h : Large j) (s : SliceAt b m) :
    literal (item k (emit s)) P o A.volumes (List.ofFn j) w =
      framed (frame s.val) P o j w (A.volumes b m) := by
  let D := item k (emit s)
  have e : (List.ofFn j).length = D.b + 1 := List.length_ofFn
  have u : atLength D (List.ofFn j) e = j :=
    List.ofFn_injective (length_eq D (List.ofFn j) e)
  rw [literal,dif_pos e,u,painted _ _ _ _ _ _ h]
  exact framed_pull _ _ _ _ _ _ _

theorem assembled (j : Fin (b+1) → Key I)
    (h : Large j) (hb : 1 ≤ b) :
    (∑ s : Admissible m, literal (item k s) P o A.volumes (List.ofFn j) w) =
      integral P o j w (A.volumes b m) := by
  rw [sum_framed]
  have e : (∑ s : SliceAt b m,framed (frame s.val) P o j w (A.volumes b m)) =
      ∑ s : Top b m,framed (frame s) P o j w (A.volumes b m) := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro s ne
      exact excluded P o w A.volumes s j h hb (fun hs => ne ⟨⟨s,hs⟩,rfl⟩)
    exact fun _ => rfl
  rw [← e]
  symm
  apply Fintype.sum_of_injective emit emit_inj
  · intro s ne
    rw [literal,dif_neg]
    intro q
    apply ne
    apply exists_at
    change (List.ofFn j).length = s.1.val+1 at q
    rw [List.length_ofFn] at q
    omega
  exact fun s => (matched P o w A j h s).symm

#print axioms emit_inj
#print axioms exists_at
#print axioms matched
#print axioms assembled
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
