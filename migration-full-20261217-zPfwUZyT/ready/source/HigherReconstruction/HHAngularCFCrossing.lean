import HigherReconstruction.HHAngularCFResidual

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


def prefixDegree (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ) (v : Vertex b m) : ℤ :=
  ∑ u, if address u < address v then d₀ u + duals a u else 0

variable (G : Graph b m) (c : Colour b m I)

def subtract (d₀ : Vertex b m → ℤ) (e : Slot b m) (v : Vertex b m) :=
  d₀ v - charge G c e v

/-- In τₛₜ=(-1)^ε ∂dualₛ∂xₜ the target derivative acts first.
Its degree change therefore appears in the prefix for the second
derivative. The body at the source precedes its dual monomial. -/
def crossing (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ) (e : Slot b m) : ℤ :=
  axisDegree (c e)
    - axisDegree (c e) * prefixDegree a d₀ (G.dst e)
    - dual c e * (prefixDegree a (subtract G c d₀ e) (.inl (G.src e))
      + subtract G c d₀ e (.inl (G.src e)))

theorem prefix_step (a : Axis b I → ℕ) (d₀ : Vertex b m → ℤ) (e : Slot b m)
    (v : Vertex b m) :
    prefixDegree a (subtract G c d₀ e) v =
      prefixDegree a d₀ v -
        if address (G.dst e) < address v then axisDegree (c e) else 0 := by
  have q : (∑ u, if address u < address v then charge G c e u else 0) =
      if address (G.dst e) < address v then axisDegree (c e) else 0 := by
    rw [Finset.sum_eq_single (G.dst e)]
    · simp only [charge,if_true]
    · intro u _ h; simp [charge,Ne.symm h]
    · simp
  rw [← q,prefixDegree,prefixDegree,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  rw [subtract]
  split <;> ring

variable {G c} {a : Axis b I → ℕ} {l : List (Slot b m)} {e : Slot b m}

theorem Fits.prefix_at (h : Fits G c a (e::l)) (s : Suffix (e::l))
    (d₀ : Vertex b m → ℤ) (v : Vertex b m) :
    prefixDegree a (current G c d₀ (e::l)) v = before G c d₀ e v := by
  simp only [prefixDegree,before,h.degree s d₀]

theorem Fits.crossing_at (h : Fits G c a (e::l)) (s : Suffix (e::l))
    (d₀ : Vertex b m → ℤ) :
    Weight.χ k (crossing G c a (current G c d₀ (e::l)) e) =
      Weight.χ k (operator G c d₀ e) := by
  rw [crossing,prefix_step,h.prefix_at s,h.prefix_at s,subtract,current_at G c d₀ s,
    charge,operator,dual]
  apply Weight.sign_congr
  cases ce : c e <;> simp only [axisDegree] <;> split_ifs <;> omega

#print axioms prefix_step
#print axioms Fits.prefix_at
#print axioms Fits.crossing_at
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
