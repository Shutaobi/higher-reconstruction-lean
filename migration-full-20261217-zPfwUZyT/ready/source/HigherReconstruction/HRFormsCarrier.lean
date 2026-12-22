import HigherReconstruction.HRFormsPointDegree
import HigherReconstruction.HRFormsSimplicial

/-! The arity sum with the actual selected angular normalization on all
completed total-degree-zero cochains, still before imposing MC equations. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
open scoped TensorProduct
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W n l : ℕ}

def sourceCarrier (k I : Type) [Field k] [DecidableEq I] (W : ℕ) : SetData where
  obj n := TotalZero k I W n
  pull u x := zeroPull u x
  id := by
    intro n x
    funext a
    change changeForm (U:=↥(piece k n a)) (V:=↥(piece k n a))
      (towerIn k I W (0-a)) (downIn k I W (0-a))
      (pullPiece k (id : Fin (n+1) → Fin (n+1)) a) (x a) = x a
    rw [piece_id,changeForm_id]
  comp := by
    intro b c d u v x
    funext a
    simp only [zeroPull,changeForm_comp,piece_comp]
    rfl

abbrev Answer (P : Palette k I) (W n f : ℕ) :=
  (arrays P W (-(f:ℤ))).Limit (piece k n f)

def targetCarrier (P : Palette k I) (W : ℕ) : SetData where
  obj n := ∀ f, Answer P W n f
  pull {n m} u x f := changeForm (U:=↥(piece k m f)) (V:=↥(piece k n f))
    (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) (pullPiece k u f) (x f)
  id := by
    intro n x
    funext a
    change changeForm (U:=↥(piece k n a)) (V:=↥(piece k n a))
      (towerOut P W (-(a:ℤ))) (downOut P W (-(a:ℤ)))
      (pullPiece k (id : Fin (n+1) → Fin (n+1)) a) (x a) = x a
    rw [piece_id,changeForm_id]
  comp := by
    intro b c d u v x
    funext a
    rw [changeForm_comp,piece_comp]
    rfl

variable (T : Series P W)

def pointGrade (x : TotalZero k I W n) (f : ℕ) : Answer P W n f :=
  (pointForm_degree T f x).exists.choose

theorem pointGrade_read (x : TotalZero k I W n) (f : ℕ) :
    changeForm (U:=↥(piece k n f)) (V:=Forms k n) (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ))) (piece k n f).subtype (pointGrade T x f) =
      pointForm T f x :=
  (pointForm_degree T f x).exists.choose_spec

theorem pointGrade_pull (θ : Fin (l+1) → Fin (n+1)) (x : TotalZero k I W n) (f : ℕ) :
    changeForm (U:=↥(piece k n f)) (V:=↥(piece k l f)) (towerOut P W (-(f:ℤ))) (downOut P W (-(f:ℤ)))
      (pullPiece k θ f) (pointGrade T x f) = pointGrade T (zeroPull θ x) f := by
  refine (pointForm_degree T f (zeroPull θ x)).unique ?_ (pointGrade_read T (zeroPull θ x) f)
  rw [changeForm_comp,← pointForm_pull T θ f x,← pointGrade_read T x f,changeForm_comp]
  rfl

def carrierMap : Map (sourceCarrier k I W) (targetCarrier P W) where
  app _ x := pointGrade T x
  natural u x := funext (pointGrade_pull T u x)

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable [CharZero k] {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

def selectedCarrier : Map (sourceCarrier k I W) (targetCarrier P W) :=
  carrierMap ((Cubic.selected A o P).flow hw)

theorem selectedCarrier_at (x : TotalZero k I W n) (f m : ℕ) :
    (piece k n f).subtype.lTensor (towerOut P W (-(f:ℤ)) m)
      (((selectedCarrier A o P hw).app n x f).val m) =
      ∑ j ∈ Finset.range m, (pointTerm ((Cubic.selected A o P).flow hw) f x j).val m :=
  congrArg (fun z : OutDegree P W (-(f:ℤ)) n => z.val m)
    (pointGrade_read ((Cubic.selected A o P).flow hw) x f)

#print axioms pointGrade_read
#print axioms pointGrade_pull
#print axioms carrierMap
#print axioms selectedCarrier_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
