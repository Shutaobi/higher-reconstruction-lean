import HigherReconstruction.PaperJoins.Sec033ActualPeriodDGFoldMultiplicationLeibniz

/-! Fold the GIVEN period-linear strict DGA quasi-isomorphism zigzag.
The original Arrow is a literal existing DiagonalDGA.Morphism
(RingHom.id k); retaining it also recovers the original Morita.Zigzag
on forgetting the period action. Only the actual degree 0/1 components
of those exact maps are used in the folded zigzag. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA
open HigherReconstruction.DiagonalTower
universe u v
variable {k : Type u} [Field k]
set_option maxHeartbeats 1100000

structure ActualPeriodMarkedObject33 (k : Type u) [Field k] where
  algebra : Algebra.{u,v} k
  chosen : ActualPeriodicDG33 algebra

variable {X Y Z : ActualPeriodMarkedObject33.{u,v} k}

structure ActualPeriodMarkedArrow33 (X Y : ActualPeriodMarkedObject33.{u,v} k) where
  original : Morphism (RingHom.id k) X.algebra Y.algebra
  quasi : Quasi original.f
  period_linear : ∀ n (x : X.algebra.c.X n),
    original.f.app (n+2) (X.chosen.period.up n x) =
      Y.chosen.period.up n (original.f.app n x)

def ActualPeriodMarkedArrow33.nativeChain (F : ActualPeriodMarkedArrow33 X Y) :
    Chain X.algebra.c Y.algebra.c where
  app n :=
    { toFun := F.original.f.app n
      map_add' x y := map_add (F.original.f.app n) x y
      map_smul' r x := map_smul (F.original.f.app n) r x }
  comm n x := F.original.f.comm n x

theorem ActualPeriodMarkedArrow33.nativeQuasi (F : ActualPeriodMarkedArrow33 X Y) :
    Quasi F.nativeChain where
  lift := F.quasi.lift
  detect := F.quasi.detect

theorem ActualPeriodMarkedArrow33.nativePeriod (F : ActualPeriodMarkedArrow33 X Y) :
    RespectsDegreeTwoPeriod33 X.chosen.period Y.chosen.period F.nativeChain :=
  F.period_linear

/-- The actual original quasi-isomorphism of DGAs with a fixed period
action throughout the zigzag. -/
inductive ActualPeriodMarkedZigzag33 : ActualPeriodMarkedObject33.{u,v} k →
    ActualPeriodMarkedObject33.{u,v} k → Prop
  | right {X Y} (F : ActualPeriodMarkedArrow33 X Y) : ActualPeriodMarkedZigzag33 X Y
  | symm {X Y} (h : ActualPeriodMarkedZigzag33 X Y) : ActualPeriodMarkedZigzag33 Y X
  | trans {X Y Z} (h : ActualPeriodMarkedZigzag33 X Y) (h' : ActualPeriodMarkedZigzag33 Y Z) :
      ActualPeriodMarkedZigzag33 X Z

theorem ActualPeriodMarkedZigzag33.forgetPeriod (h : ActualPeriodMarkedZigzag33 X Y) :
    HigherReconstruction.PointRecovery.Morita.Zigzag X.algebra Y.algebra := by
  induction h with
  | right F => exact .right F.original F.quasi
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

/-- A genuine dg algebra map on the two concrete parity pieces.
All multiplication, differential, and homology conditions refer to the
literal already constructed folded operations. -/
structure ActualFoldedDGArrow33 (X Y : ActualPeriodMarkedObject33.{u,v} k) where
  app : ∀ a : Bool, X.algebra.c.X (foldDegree33 a) →ₗ[k] Y.algebra.c.X (foldDegree33 a)
  one : app false X.algebra.u = Y.algebra.u
  diff : ∀ a x, actualFoldDiff33 Y.chosen a (app a x) =
    app (!a) (actualFoldDiff33 X.chosen a x)
  mul : ∀ a b x y, app (foldParitySum33 a b) (actualFoldMul33 X.chosen a b x y) =
    actualFoldMul33 Y.chosen a b (app a x) (app b y)
  lift0 : ∀ (y : Y.algebra.c.X 0), Y.chosen.period.evenDiff y=0 →
    ∃ x : X.algebra.c.X 0, X.chosen.period.evenDiff x=0 ∧
      ∃ w : Y.algebra.c.X 1, (show Y.algebra.c.X 0 from app false x)+Y.chosen.period.oddDiff w=y
  detect0 : ∀ (x : X.algebra.c.X 0), X.chosen.period.evenDiff x=0 →
    (∃ w : Y.algebra.c.X 1,Y.chosen.period.oddDiff w=app false x) →
      ∃ a : X.algebra.c.X 1,X.chosen.period.oddDiff a=x
  lift1 : ∀ (y : Y.algebra.c.X 1), Y.chosen.period.oddDiff y=0 →
    ∃ x : X.algebra.c.X 1, X.chosen.period.oddDiff x=0 ∧
      ∃ w : Y.algebra.c.X 0,(show Y.algebra.c.X 1 from app true x)+Y.chosen.period.evenDiff w=y
  detect1 : ∀ (x : X.algebra.c.X 1), X.chosen.period.oddDiff x=0 →
    (∃ w : Y.algebra.c.X 0,Y.chosen.period.evenDiff w=app true x) →
      ∃ a : X.algebra.c.X 0,X.chosen.period.evenDiff a=x

/-- Fold the same original map on actual parity components. The odd-odd
product is preserved because the original map commutes with the chosen
period multiplication on every degree, not only with its class. -/
def ActualPeriodMarkedArrow33.folded (F : ActualPeriodMarkedArrow33 X Y) :
    ActualFoldedDGArrow33 X Y where
  app a := F.nativeChain.app (foldDegree33 a)
  one := F.original.one
  diff a x := by
    cases a
    · exact fold_period_chain_even33 X.chosen.period Y.chosen.period F.nativeChain x
    · exact fold_period_chain_odd33 X.chosen.period Y.chosen.period F.nativeChain F.nativePeriod x
  mul a b x y := by
    cases a <;> cases b
    · exact F.original.mul rfl x y
    · exact F.original.mul rfl x y
    · exact F.original.mul rfl x y
    · change F.original.f.app 0 ((X.chosen.period.up 0).symm (X.algebra.m rfl x y)) =
        (Y.chosen.period.up 0).symm (Y.algebra.m rfl (F.original.f.app 1 x) (F.original.f.app 1 y))
      apply (Y.chosen.period.up 0).injective
      rw [←F.period_linear 0,LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact F.original.mul (rfl : (1:ℤ)+1=2) x y
  lift0 := (fold_period_quasi33 X.chosen.period Y.chosen.period F.nativeChain F.nativeQuasi).lift0
  detect0 := (fold_period_quasi33 X.chosen.period Y.chosen.period F.nativeChain F.nativeQuasi).detect0
  lift1 := (fold_period_quasi33 X.chosen.period Y.chosen.period F.nativeChain F.nativeQuasi).lift1
  detect1 := (fold_period_quasi33 X.chosen.period Y.chosen.period F.nativeChain F.nativeQuasi).detect1

/-- The finite parity-dg comparison obtained by folding, including the
same directions of each strict quasi-isomorphism. -/
inductive ActualFoldedDGZigzag33 : ActualPeriodMarkedObject33.{u,v} k →
    ActualPeriodMarkedObject33.{u,v} k → Prop
  | right {X Y} (F : ActualFoldedDGArrow33 X Y) : ActualFoldedDGZigzag33 X Y
  | symm {X Y} (h : ActualFoldedDGZigzag33 X Y) : ActualFoldedDGZigzag33 Y X
  | trans {X Y Z} (h : ActualFoldedDGZigzag33 X Y) (h' : ActualFoldedDGZigzag33 Y Z) :
      ActualFoldedDGZigzag33 X Z

theorem actualFoldedDGZigzag33 (h : ActualPeriodMarkedZigzag33 X Y) :
    ActualFoldedDGZigzag33 X Y := by
  induction h with
  | right F => exact .right F.folded
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

#print axioms ActualPeriodMarkedZigzag33.forgetPeriod
#print axioms ActualPeriodMarkedArrow33.folded
#print axioms actualFoldedDGZigzag33
end HigherReconstruction.DiagonalDGA
