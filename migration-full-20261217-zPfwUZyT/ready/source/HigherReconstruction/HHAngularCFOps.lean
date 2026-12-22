import HigherReconstruction.HHAngularCFIndex
/-! Direct sign bookkeeping for the multi-aerial differential forms
in Cattaneo–Felder, Appendix A.8, equation (9). Slots enumerate the
forms, operators act right-to-left. This file separates tensor calculus
from integration, in particular from any normalization of dφ. -/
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

abbrev Colour (b m : ℕ) (I : Type) := Slot b m → Option I

def dual (c : Colour b m I) (e : Slot b m) : ℤ := 1 - axisDegree (c e)

def groundDegree (d : Vertex b m → ℤ) : Fin m → ℤ :=
  fun i => d (.inr i)

/-- Degree of the polynomial coefficient still present when slot
e acts. Each operator to its right has already differentiated at
its target. The dual letters are on the right of that coefficient. -/
def body (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e : Slot b m) (v : Vertex b m) : ℤ :=
  d v - ∑ t, if position e < position t ∧ G.dst t = v then axisDegree (c t) else 0

def remains (G : Graph b m) (c : Colour b m I) (e : Slot b m) (v : Vertex b m) : ℤ :=
  ∑ t, if position t ≤ position e ∧ Sum.inl (G.src t) = v then dual c t else 0

def before (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e : Slot b m) (v : Vertex b m) : ℤ :=
  ∑ u, if address u < address v then body G c d e u + remains G c e u else 0

/-- τ = ∑ (-1)^ε ∂dual ⊗ ∂coordinate. The only odd dual is
the single Euler dual at an aerial vertex. No two odd dual letters
have to be exchanged within that vertex. -/
def operator (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e : Slot b m) : ℤ :=
  axisDegree (c e)
  - axisDegree (c e) * before G c d e (G.dst e)
  - dual c e * (before G c d e (.inl (G.src e)) + body G c d e (.inl (G.src e)))

def originalDegree (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (i : Fin (b+1)) : ℤ :=
  d (.inl i) + ∑ t, if G.src t = i then dual c t else 0

def exchanges (b m : ℕ) : ℤ :=
  ∑ t : Slot b m, ∑ u : Slot b m, if position t < position u then (1:ℤ) else 0

/-- Optional (Euler) dual is moved to the right in each source before
these operator signs are used. Its scalar u is included in d. -/
def exponent (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ) : ℤ :=
  ((∑ i, originalDegree G c d i) - 1) * (m:ℤ)
   + (∑ e,operator G c d e) - exchanges b m + CF.suspend (groundDegree d)

theorem sumMod {A : Type} [Fintype A] (f g : A → ℤ)
    (h : ∀ i,f i ≡ g i [ZMOD 2]) :
    (∑ i,f i) ≡ ∑ i,g i [ZMOD 2] := by
  suffices ∀ s : Finset A, (∑ i ∈ s,f i) ≡ ∑ i ∈ s,g i [ZMOD 2] from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

variable (G : Graph b m) (c : Colour b m I)
  {d d' : Vertex b m → ℤ} (h : ∀ v, d v ≡ d' v [ZMOD 2])

include h in
theorem body_mod (e : Slot b m) (v : Vertex b m) :
    body G c d e v ≡ body G c d' e v [ZMOD 2] := (h v).sub_right _

include h in
theorem before_mod (e : Slot b m) (v : Vertex b m) :
    before G c d e v ≡ before G c d' e v [ZMOD 2] := by
  apply sumMod
  intro u
  split
  · exact (body_mod G c h e u).add_right _
  · rfl

include h in
theorem operator_mod (e : Slot b m) :
    operator G c d e ≡ operator G c d' e [ZMOD 2] :=
  (((before_mod G c h e _).mul_left _).sub_left _).sub
    (((before_mod G c h e _).add (body_mod G c h e _)).mul_left _)

include h in
theorem exponent_mod : exponent G c d ≡ exponent G c d' [ZMOD 2] := by
  refine (Int.ModEq.sub_right _ (Int.ModEq.add ?_ (sumMod _ _ (operator_mod G c h)))).add ?_
  · exact ((sumMod _ _ (fun i => (h (.inl i)).add_right _)).sub_right _).mul_right _
  · apply sumMod
    intro i
    apply sumMod
    intro j
    split
    · exact (h (.inr i)).sub_right _
    · rfl

/-- Nonzero colour parities never both occur in a single τ summand. -/
theorem dual_disjoint (e : Slot b m) : dual c e * axisDegree (c e) ≡ 0 [ZMOD 2] := by
  unfold dual
  cases c e <;> simp only [axisDegree] <;> decide

#print axioms sumMod
#print axioms body_mod
#print axioms before_mod
#print axioms operator_mod
#print axioms exponent_mod
#print axioms dual_disjoint
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
