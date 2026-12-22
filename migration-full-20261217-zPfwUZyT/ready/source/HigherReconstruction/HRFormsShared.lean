import HigherReconstruction.HRFormsCarrier
import HigherReconstruction.HRFormsActualOps

/-! The source of the Taylor sum and the graded carrier for curvature agree:
the only reindexing converts 0-a into -a. Target degrees agree by definition.
This puts the actual completed series and curvature in the same types. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W n l : ℕ}
variable (o : Weight.Labels I)
set_option maxHeartbeats 600000

def alignIn (k I : Type) [Field k] [DecidableEq I] (W n a : ℕ) {p q : ℤ} (h : p=q) :
    (vectors k I W p).Limit (piece k n a) ≃ (vectors k I W q).Limit (piece k n a) := by
  subst q; exact Equiv.refl _

omit [Fintype I] in
theorem alignIn_pull (θ : Fin (l+1) → Fin (n+1)) (a : ℕ) {p q : ℤ} (h : p=q)
    (x : (vectors k I W p).Limit (piece k n a)) :
    changeForm (U:=↥(piece k n a)) (V:=↥(piece k l a))
      (towerIn k I W q) (downIn k I W q) (pullPiece k θ a) (alignIn k I W n a h x) =
    alignIn k I W l a h
      (changeForm (U:=↥(piece k n a)) (V:=↥(piece k l a))
        (towerIn k I W p) (downIn k I W p) (pullPiece k θ a) x) := by
  subst q; rfl

def transport (k : Type) [Field k] (o : Weight.Labels I) (W n : ℕ) :
    (polyOps k o W).Zero n ≃ TotalZero k I W n :=
  Equiv.piCongrRight fun a : ℕ => alignIn k I W n a (zero_sub (a:ℤ)).symm

theorem transport_pull (θ : Fin (l+1) → Fin (n+1)) (x : (polyOps k o W).Zero n) :
    zeroPull θ (transport k o W n x) =
      transport k o W l ((polyOps k o W).restrict θ x) :=
  funext fun a => alignIn_pull (k:=k) (I:=I) (W:=W) θ a (zero_sub (a:ℤ)).symm (x a)

variable [CharZero k] (T : Series P W)

def onForms (x : (polyOps k o W).Zero n) : (hochOps P W).Zero n :=
  pointGrade T (transport k o W n x)

theorem onForms_pull (θ : Fin (l+1) → Fin (n+1)) (x : (polyOps k o W).Zero n) :
    (hochOps P W).restrict θ (onForms o T x) =
      onForms o T ((polyOps k o W).restrict θ x) := by
  rw [onForms,onForms,← transport_pull]
  exact funext fun a => pointGrade_pull T θ (transport k o W n x) a

theorem onForms_read (x : (polyOps k o W).Zero n) (f : ℕ) :
    (hochOps P W).read (onForms o T x) f =
      pointForm T f (transport k o W n x) :=
  pointGrade_read T (transport k o W n x) f

#print axioms transport_pull
#print axioms onForms_pull
#print axioms onForms_read
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
