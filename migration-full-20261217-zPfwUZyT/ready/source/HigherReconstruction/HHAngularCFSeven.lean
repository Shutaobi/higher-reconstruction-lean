import HigherReconstruction.HHAngularCFProp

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


namespace Unsuspend
variable {S : Type} (g : S → ℤ)


def support (B : Binary k I) (i j : Key I) : Finset (Key I) :=
  (Grid.lane I (W:=2) (by decide) (Grid.deg i + Grid.deg j)
    (Weight.wt 2 i + Weight.wt 2 j)).filter fun t => B i j t ≠ 0

variable {B : Binary k I} {o : Weight.Labels I}

theorem support_eq (h : Matches o B) (i j : Key I) :
    support B i j = support₂ o k i j := by
  simp only [support,support₂,h i j,ne_eq,neg_eq_zero]

theorem support_iff (h : Matches o B) (i j t : Key I) :
    t ∈ support B i j ↔ B i j t ≠ 0 := by
  simp only [support_eq h,support₂_iff,h i j,ne_eq,neg_eq_zero]

/-- The target of CF (7), read on the unnormalized polarization:
all ordered shuffles, and the two-block invariant quotient factor. -/
def post (U : Grid.Table P) (j : Fin n → Key I) : Arrays P :=
  (2:k)⁻¹ • Grid.Sym.orderedFaces j (fun a b =>
    Q₂ (susp P) (Grid.index a) (Grid.index b) (U a) (U b))

/-- The source, read on the very same tensor: the coefficient of a
single unordered pair (i,j), i<j, uses the full bilateral Q₂. -/
def pre (U : Grid.Table P) (B : Binary k I) (j : Fin n → Key I) : Arrays P :=
  ∑ p : Ordered n, Weight.χ k (Stokes.exponent j p) •
    (∑ t ∈ support B (j p.val.1) (j p.val.2),
        B (j p.val.1) (j p.val.2) t • U (t::Grid.sublist j (mark p)ᶜ))

theorem move_post (h : Typed R) (j : Fin n → Key I) :
    move (susp P) (outerQ R j) = -post (undo R) j := by
  simp only [outer_shuffle,post,Grid.Sym.orderedFaces,map_smul,map_sum,outside h,
    smul_neg,sum_neg_distrib,undo]

theorem move_pre (h : Matches o B) (R : Grid.Table P) (j : Fin n → Key I) :
    move (susp P) (innerQ R o j) = -pre (undo R) B j := by
  simp only [innerQ,pairQ_eq,pre,undo,support_eq h,map_smul,map_sum,
    show ∀ i j t, B i j t = -Weight.entry t (Grid.pair o k i j) from h,
    neg_smul,sum_neg_distrib,neg_neg,smul_neg]

def Seven (B : Binary k I) (U : Grid.Table P) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ j : Fin n → Key I, (∀ i,0 ≤ (j i).r) →
  ∀ w : List (E P), (∀ x ∈ w,0 ≤ x.2) → post U j w = pre U B j w

theorem seven_iff (h : Matches o B) (t : Typed R) :
    Seven B (undo R) ↔ PolarizedIdentity o R := by
  have p {m : ℕ} (j : Fin m → Key I) (w : List (E P)) :
      post (undo R) j w = pre (undo R) B j w ↔ outerQ R j w = innerQ R o j w := by
    rw [← move_iff (outerQ R j),move_post t,move_pre h]
    simp only [Pi.neg_apply,neg_inj]
  constructor
  · exact fun x _ hn j h' w hw => (p j w).mp (x hn j h' w hw)
  · exact fun x _ hn j h' w hw => (p j w).mpr (x hn j h' w hw)

#print axioms support_eq
#print axioms support_iff
#print axioms move_post
#print axioms move_pre
#print axioms seven_iff
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
