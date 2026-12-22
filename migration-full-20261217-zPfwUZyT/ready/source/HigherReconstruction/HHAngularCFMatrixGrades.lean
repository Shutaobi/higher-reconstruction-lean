import HigherReconstruction.HHAngularCFLift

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


def Small (a : Axis b I → ℕ) : Prop := ∀ i, a (i,none) ≤ 1

def Rated (d₀ : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) : Prop :=
  ∀ v, ∃ p : ℤ, Hom (x v) (d₀ v,p)

def total (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ) : Vertex b m → ℤ :=
  fun v => d₀ v + duals a v

theorem stock_small (a : Profile b I) : Small (stock a) := by
  intro i
  rw [stock,Weight.eta]; split <;> simp

theorem Small.step {a : Axis b I → ℕ} (h : Small a) (s : Axis b I) :
    Small (remaining a s) := by
  intro i
  have e := h i
  unfold remaining
  split <;> omega

variable (P : Palette k I)
theorem initial_rated (o : Weight.Labels I)
    (j : Fin (b+1) → Key I) (w : Fin m → E P) :
    Rated (exactDegree P j w) (sample o j w) := by
  intro v
  have a := sample_hom o j w v
  rcases v with i|i
  · exact ⟨_,a⟩
  · exact ⟨_,a⟩

variable (G : Graph b m) (r : Option I) (e : Slot b m)
theorem Rated.step {d₀ : Vertex b m → ℤ} {x : Inputs (Vertex b m) k I}
    (h : Rated d₀ x) :
    Rated (subtract G (constant r) d₀ e) (applyCoord P G (constant r) x e) := by
  intro v
  obtain ⟨p,u⟩ := h v
  by_cases y : G.dst e = v
  · rw [applyCoord,if_pos y,subtract,charge,if_pos y]
    have z := Hom.hit P u (flag r)
    refine ⟨p+(flag r).shift.2,?_⟩
    have hz : (d₀ v,p) + (flag r).shift =
        (d₀ v - axisDegree (constant (b:=b) (m:=m) r e),p+(flag r).shift.2) := by
      ext <;> cases r <;> simp [flag,Label.shift,axisDegree,constant] <;> omega
    rw [hz] at z
    exact z
  · simp only [applyCoord,if_neg y,subtract,charge,sub_zero]
    exact ⟨_,u⟩

theorem advance_eq (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ)
    (h : 0 < a (G.src e,r)) :
    advance G (total a d₀) e r =
      total (remaining a (G.src e,r)) (subtract G (constant r) d₀ e) := by
  funext v
  have p := duals_step (G:=G) (c:=constant r) (a:=a) (e:=e) h v
  simp only [site,constant,pending,dual] at p
  simp only [advance,bump,total,subtract,charge,constant,p]
  ring

#print axioms stock_small
#print axioms Small.step
#print axioms initial_rated
#print axioms Rated.step
#print axioms advance_eq
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
