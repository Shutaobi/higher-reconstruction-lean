import HigherReconstruction.LMBlock
import HigherReconstruction.DiagonalSelectedCOSPair
/-! The normalized COS unit on all of the shifted labels, read before
Yoneda. This is the actual external mixed Taylor input; its entire
unary restriction is identified at once with the same UniversalFamily
used in each end leg. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100

open Characteristic.Unfold

variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}


def mixed (H : Incidence A O) (x y : O) :
    Letters k (HomLabel H x y) →ₗ[k] Letters k A :=
  Finsupp.lmapDomain k k Subtype.val

structure Whole (D : Grid C objects) (U : UniversalFamily g u m W C objects) where
  F : List A → Letters k D.Key
  chain : CoalChain g D.g m D.raw F
  typed : IncidenceRow H D.inc F
  grade : ∀ w, w ≠ [] → ∀ b ∈ (F w).support, D.g b = degree g w
  off : ∀ w, (¬ ∃ x y, H.Path x y w) → F w = 0
  none : F [] = 0
  strict : ∀ w, (∃ x, u x ∈ w) → w.length ≠ 1 → F w = 0
  first : ∀ x y n (v : (zeroCode k (g ∘ (Subtype.val : HomLabel H x y → A))).X n),
    unary F (mixed H x y v.val) = D.put x y n ((U.r x y).app n v)

namespace Whole
variable (P : Whole D U)

/-- The full arity-one comparison, including genuine mixed cochains. -/
theorem read (x y : O) (n : ℤ) (v : (zeroCode k (g ∘ (Subtype.val : HomLabel H x y → A))).X n) :
    D.read x y n (unary P.F (mixed H x y v.val)) = (U.r x y).app n v := by
  rw [P.first,D.read_put]

theorem id (x : O) :
    P.F [u x] = D.put x x 0 (C.dg.id (objects x)) := by
  have e := P.first x x 0 (unitCell _ (W.corner_unit x) (W.corner_unit_degree x))
  rw [U.strict_mark x] at e
  change unary P.F (mixed H x x (Finsupp.single (W.corner_unit x) 1)) = _ at e
  rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single] at e
  exact e

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℤ → Type}
  [∀ n, Fintype (J n)] {x : O}

theorem same_leg (Z : AnchoredArrow k A (Sigma J) H x)
    (v : Z.Valid g (susp J)) (T : SideData k I false J) (q : T.FullValid Z.source)
    (leg : FixedUniversalLeg Z g v T q C objects (U.r x x))
    (Y : C.dg.Embedding M.dg) (n : ℤ) (z : (zeroCode k (susp J)).X n) :
    (Y.arrow.f (objects x) (objects x)).app n
      (D.read x x n (unary P.F (unary (wholeTerms Z) z.val))) =
    (AtUniversalUnit.intoPerfect Z g v T q C M objects
      (FixedUniversalLeg.atUniversal Z g v T q C objects _ leg (U.quasi x x)) Y).f.app n
      (leg.eta.app n z) := by
  rw [wholeTerms_read_degree Z g v]
  change (Y.arrow.f _ _).app n
    (D.read x x n (unary P.F (mixed H x x (((cornerFirst Z g v).app n z).val)))) =
      (Y.arrow.f _ _).app n ((leg.right.f.comp leg.eta).app n z)
  rw [P.read, leg.rightSquare]
  rfl

#print axioms same_leg
end Whole

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
