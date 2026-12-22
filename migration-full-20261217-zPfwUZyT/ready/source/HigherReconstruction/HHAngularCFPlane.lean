import HigherReconstruction.HHAngularCFBasePart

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

variable (o : Weight.Labels I)

/-- Finite polynomial span. The ordinary commuting dual powers
appear in the stock `a`; the degree −1 dual of u occurs at most once. -/
def plane (k : Type) [Field k] [CharZero k] (p : ℤ) : Submodule k (LP k I) :=
  Submodule.span k {x | ∃ (a : Option I → ℕ) (z : ℤ × Finset I), a none ≤ 1 ∧
    0 ≤ z.1 ∧ 2*z.1+z.2.card-(a none:ℤ)=p ∧
    x = Relabel.slot o a (joint o k z)}

theorem plane_mem {a : Option I → ℕ} (ha : a none ≤ 1) (hv : v ∈ basePart o k p) :
    Relabel.slot o a v ∈ plane o k (p-(a none:ℤ)) := by
  refine Submodule.span_induction
    (p:=fun x _ => Relabel.slot o a x ∈ plane o k (p-(a none:ℤ))) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨z,hz,hd,rfl⟩
    exact Submodule.subset_span ⟨a,z,ha,hz,congrArg (·-(a none:ℤ)) hd,rfl⟩
  · simp
  · intro x y _ _ h g
    rw [map_add]
    exact Submodule.add_mem _ h g
  intro r x _ h
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

variable {o} {x : LP k I}
theorem projected (h : x ∈ plane o k p) :
    Relabel.project o x ∈ basePart o k p := by
  refine Submodule.span_induction
    (p:=fun y _ => Relabel.project o y ∈ basePart o k p) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨a,z,_,hz,hd,rfl⟩
    rw [Relabel.project_slot]
    split
    · subst a
      exact Submodule.subset_span ⟨z,hz,by simpa using hd,rfl⟩
    exact Submodule.zero_mem _
  · simp
  · intro x y _ _ h g
    rw [map_add]
    exact Submodule.add_mem _ h g
  intro r y _ h
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

theorem debited (r : Option I) (h : x ∈ plane o k p) :
    Grid.CFSource.dual o r x ∈ plane o k (p-(1-axisDegree r)) := by
  refine Submodule.span_induction
    (p:=fun y _ => Grid.CFSource.dual o r y ∈ plane o k (p-(1-axisDegree r))) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨a,z,ha,hz,hd,rfl⟩
    cases r with
    | none =>
      rw [Relabel.dual_u_joint o a ha]
      by_cases h₀ : a none = 0
      · simp [h₀]
      apply Submodule.smul_mem
      apply Submodule.smul_mem
      have hs := Relabel.spent_none a ha
      refine Submodule.subset_span ⟨_,z,hs.le.trans (show (0:ℕ) ≤ 1 by decide),hz,?_,rfl⟩
      rw [hs,axisDegree]
      omega
    | some i =>
      rw [Relabel.dual_theta]
      apply Submodule.smul_mem
      have hs : Relabel.spend a (some i) none = a none := by simp [Relabel.spend]
      refine Submodule.subset_span ⟨_,z,hs.le.trans ha,hz,?_,rfl⟩
      rw [hs,axisDegree]
      omega
  · simp
  · intro x y _ _ h g
    rw [map_add]
    exact Submodule.add_mem _ h g
  intro r y _ h
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

#print axioms plane_mem
#print axioms projected
#print axioms debited
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
