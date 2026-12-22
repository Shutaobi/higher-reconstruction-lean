import HigherReconstruction.DiagonalCobarLadder

/-! # The unrestricted product totalization is an actual right dg module -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Cobar
variable (S : Cobar Q)

abbrev terms (X : Q.Obj) (n : ℤ) := ((many S.col).c X).X n

def extra (X : Q.Obj) (n : ℤ) : S.terms X n →ₗ[Λ] S.terms X (n+1) :=
  LinearMap.pi fun i => match i with
    | 0 => 0
    | j+1 => (S.b j X n).comp (LinearMap.proj j)

theorem extra_zero (X : Q.Obj) (n : ℤ) (z : S.terms X n) : S.extra X n z 0 = 0 := rfl

theorem extra_succ (X : Q.Obj) (n : ℤ) (z : S.terms X n) (i : ℕ) :
    S.extra X n z (i+1) = S.b i X n (z i) := rfl

def d (X : Q.Obj) (n : ℤ) : S.terms X n →ₗ[Λ] S.terms X (n+1) :=
  ((many S.col).c X).d n + S.extra X n

theorem d_zero (X : Q.Obj) (n : ℤ) (z : S.terms X n) :
    S.d X n z 0 = ((S.col 0).c X).d n (z 0) :=
  add_zero _

theorem d_succ (X : Q.Obj) (n : ℤ) (z : S.terms X n) (i : ℕ) :
    S.d X n z (i+1) = ((S.col (i+1)).c X).d n (z (i+1)) + S.b i X n (z i) := rfl

theorem dd (X : Q.Obj) (n : ℤ) (z : S.terms X n) : S.d X (n+1) (S.d X n z) = 0 := by
  funext i
  cases i with
  | zero => rw [d_zero,d_zero,((S.col 0).c X).dd];rfl
  | succ i =>
    rw [d_succ,d_succ,map_add,((S.col (i+1)).c X).dd,zero_add,b_d]
    cases i with
    | zero => rw [d_zero,neg_add_cancel];rfl
    | succ j => rw [d_succ,map_add,b_sq,add_zero,neg_add_cancel];rfl

theorem extra_act {X Z : Q.Obj} (e : n+q=t) (g : (Q.arrows X Z).X q) (z : S.terms Z n) :
    S.extra X t ((many S.col).act n q t e g z) =
      (many S.col).act (n+1) q (t+1) (shifted e) g (S.extra Z n z) := by
  funext i
  cases i with
  | zero => exact (map_zero ((S.col 0).act _ _ _ (shifted e) g)).symm
  | succ i => exact S.b_act i e g (z i)

def total : ModuleR Q where
  c X := {X := S.terms X,d := S.d X,dd := S.dd X}
  act := (many S.col).act
  unital := (many S.col).unital
  assoc := (many S.col).assoc
  leibniz {X Z} n q z g := by
    change S.d X (n+q) ((many S.col).act n q _ rfl g z) =
      (many S.col).act (n+1) q (n+q+1) (by omega) g (S.d Z n z) +
      twist n ((many S.col).act n (q+1) (n+q+1) (by omega) ((Q.arrows X Z).d q g) z)
    rw [d,d,LinearMap.add_apply,LinearMap.add_apply,(many S.col).leibniz,
      extra_act,map_add]
    exact add_right_comm _ _ _

#print axioms dd
#print axioms total
end Cobar
end
end HigherReconstruction.DiagonalEnriched
