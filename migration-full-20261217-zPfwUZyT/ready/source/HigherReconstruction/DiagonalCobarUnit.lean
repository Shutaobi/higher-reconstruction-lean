import HigherReconstruction.DiagonalCobarTotal

/-! # The augmentation is right-linear; its retraction is a map of complexes -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Cobar
variable (S : Cobar Q)

def enter (X : Q.Obj) (n : ℤ) : ((S.base 0).c X).X n →ₗ[Λ] S.terms X n :=
  LinearMap.pi fun i => match i with
    | 0 => ((S.cell 0).i.atObj X).app n
    | _+1 => 0

theorem enter_zero (X : Q.Obj) (n : ℤ) (x : ((S.base 0).c X).X n) :
    S.enter X n x 0 = ((S.cell 0).i.atObj X).app n x := rfl

theorem enter_succ (X : Q.Obj) (n : ℤ) (x : ((S.base 0).c X).X n) (i : ℕ) :
    S.enter X n x (i+1) = 0 := rfl

theorem d_enter (X : Q.Obj) (n : ℤ) (x : ((S.base 0).c X).X n) :
    S.d X n (S.enter X n x) = S.enter X (n+1) (((S.base 0).c X).d n x) := by
  funext i
  cases i with
  | zero => rw [d_zero,enter_zero,enter_zero,((S.cell 0).i.atObj X).comm]
  | succ i =>
    rw [d_succ,enter_succ,enter_succ,map_zero,zero_add]
    cases i with
    | zero => rw [enter_zero,b_i]
    | succ j => rw [enter_succ,map_zero]

def unit : Natural (S.base 0) S.total where
  atObj X := {app := S.enter X,comm := S.d_enter X}
  natural {X Z} n q t e g x := by
    funext i
    cases i with
    | zero => exact (S.cell 0).i.natural n q t e g x
    | succ i => exact (map_zero ((S.col (i+1)).act n q t e g)).symm

def read (X : Q.Obj) : Chain (S.total.c X) ((S.base 0).c X) where
  app n := (((S.cell 0).r X).app n).comp (LinearMap.proj 0)
  comm n z := by
    change ((S.base 0).c X).d n (((S.cell 0).r X).app n (z 0)) =
      ((S.cell 0).r X).app (n+1) (S.d X n z 0)
    rw [d_zero,((S.cell 0).r X).comm]

theorem read_unit (X : Q.Obj) (n : ℤ) (x : ((S.base 0).c X).X n) :
    (S.read X).app n ((S.unit.atObj X).app n x) = x :=
  (S.cell 0).retract X n x

#print axioms unit
#print axioms read_unit
end Cobar
end
end HigherReconstruction.DiagonalEnriched
