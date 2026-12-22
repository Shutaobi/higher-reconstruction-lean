import HigherReconstruction.HHAngularCFFrames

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

variable (P : Palette k I) (o : Weight.Labels I) (w : Fin m → E P)
  [LinearOrder K] (A : Star.Analytic K k)

theorem unique_star (s : Top 0 m) : s = edges (Star.graph m) := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq ((edges (Star.graph m)).property.1.trans s.property.1.symm))
  rintro ⟨x,y⟩ h
  have ne := s.property.2 _ h
  cases y with
  | inl j => exact False.elim (ne (congrArg Sum.inl (show j=x by omega)))
  | inr j =>
    exact mem_image.mpr ⟨.inr j,mem_univ _,Prod.ext (show (0:Fin (0+1))=x by omega) rfl⟩

theorem integral_one (j : Fin 1 → Key I) :
    integral P o j w (A.volumes 0 m) = framed (Star.graph m) P o j w (A.volumes 0 m) := by
  rw [sum_framed,framed_eq (Star.graph m) _ _ _ _ A]
  exact Fintype.sum_eq_single _ fun s ne => False.elim (ne (unique_star s))

open Cubic Cubic.Flags
variable (μ : Volumes K k) (D : Ground k m)

theorem painted (j : Fin (D.b+1) → Key I) (h : Large j) :
    directSheet D P o j w μ = framed D.frame P o j w (μ D.b m) := by
  unfold directSheet framed
  have e : Function.Injective (paintEdges D (I:=I)) := by
    intro x y t;funext v;exact Option.some.inj (congrFun t v)
  apply Fintype.sum_of_injective _ e
  · intro c hc
    apply if_neg
    intro h'
    apply hc
    choose u hu using Cubic.exterior (I:=I) (G:=D.frame) (c:=c) (j:=j) h h'
    exact ⟨u,funext fun i => (hu i).symm⟩
  exact fun _ => rfl

theorem excluded (s : Top b m) (j : Fin (b+1) → Key I)
    (h : Large j) (hb : 1 ≤ b) (n : ¬ Eligible (frame s)) :
    framed (frame s) P o j w (μ b m) = 0 := by
  apply sum_eq_zero
  intro c _
  split
  · rename_i e
    by_contra v
    exact n (Cubic.nonzero (o:=o) hb s w (μ b m) h e v)
  rfl

#print axioms unique_star
#print axioms integral_one
#print axioms painted
#print axioms excluded
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
