import HigherReconstruction.HHAngularCFPlane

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



namespace Cross
namespace Matrix
open Grid.CFSource

namespace Polynomial
open Weight.CellLink (joint joint_total joint_total_support joint_width joint_width_support)
variable {p t q r : ℤ} {v u : Exterior k I}

variable {o : Weight.Labels I} {x : LP k I}

theorem differentiated (P : Palette k I) (r : Option I) (h : x ∈ plane o k p) :
    Grid.CFSource.coord o r x ∈ plane o k (p-axisDegree r) := by
  refine Submodule.span_induction
    (p:=fun y _ => Grid.CFSource.coord o r y ∈ plane o k (p-axisDegree r)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨a,⟨s,T⟩,ha,hz,hd,rfl⟩
    dsimp only at hz hd
    cases r with
    | none =>
      rw [Relabel.coord_u o P,Relabel.du_joint o P]
      by_cases hs : s = 0
      · subst s; simp
      rw [map_smul]
      apply Submodule.smul_mem
      refine Submodule.subset_span ⟨a,(s-1,T),ha,by dsimp; omega,?_,rfl⟩
      dsimp only [axisDegree]
      omega
    | some i =>
      rw [Relabel.coord_theta,Relabel.theta_joint]
      split
      · rename_i hi
        rw [map_smul]
        apply Submodule.smul_mem
        refine Submodule.subset_span ⟨a,(s,T.erase i),ha,hz,?_,rfl⟩
        have hw := Finset.card_erase_add_one hi
        dsimp only [axisDegree]
        omega
      simp
  · simp
  · intro x y _ _ h g
    rw [map_add]
    exact Submodule.add_mem _ h g
  intro r y _ h
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

variable (o : Weight.Labels I)
theorem ground (P : Palette k I) (z : E P) (hz : 0 ≤ z.2) :
    Relabel.slot o 0 (P.basic z) ∈ plane o k (Taylor.internal P false z) := by
  have e : 0 ≤ Taylor.internal P false z - Taylor.exterior P z := by
    rw [Ordinary.gap P z]; omega
  simpa using plane_mem o (a:=0) (by simp) (base_mem o (Hom.basic P z) e)

theorem aerial (k : Type) [Field k] [CharZero k] (j : Key I) (h : 0 ≤ j.r) :
    Grid.CFSource.ordinary k o j ∈ plane o k (Grid.deg j+1) := by
  rw [Relabel.start,Relabel.input_joint]
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨Relabel.counts j,(j.r + Weight.eta j.s,j.s.eraseNone),Relabel.count_bound j,
    (Grid.CFSource.nonnegative j h).1,?_,rfl⟩
  rw [← Grid.CFSource.ordinary_index,Relabel.counts]
  have e := letters_length o j
  rw [letters,Finset.length_sort] at e
  dsimp only
  rw [e,Weight.eta]
  split <;> omega

#print axioms differentiated
#print axioms ground
#print axioms aerial
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
