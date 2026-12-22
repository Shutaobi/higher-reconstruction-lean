import HigherReconstruction.DiagonalCobarUnit

/-! # The actual unbounded totalization retracts to its zeroth base over Λ -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Cobar
variable (S : Cobar Q)

def back (X : Q.Obj) (n : ℤ) : S.terms X (n+1) →ₗ[Λ] S.terms X n :=
  LinearMap.pi fun i => ((S.step i).lower X n).comp
    ((((S.cell (i+1)).r X).app (n+1)).comp (LinearMap.proj (i+1)))

theorem back_eq (X : Q.Obj) (n : ℤ) (z : S.terms X (n+1)) (i : ℕ) :
    S.back X n z i = (S.step i).lower X n (((S.cell (i+1)).r X).app (n+1) (z (i+1))) :=
  rfl

theorem back_d (X : Q.Obj) (n : ℤ) (z : S.terms X (n+1)) (i : ℕ) :
    ((S.col i).c X).d n (S.back X n z i) + S.back X (n+1) (S.d X (n+1) z) i =
      z i - ((S.cell i).i.atObj X).app (n+1) (((S.cell i).r X).app (n+1) (z i)) := by
  rw [back_eq,back_eq,(S.step i).lower_d,((S.cell (i+1)).r X).comm,
    d_succ,b_eq,map_add,(S.cell (i+1)).retract,map_add,
    (S.step i).lower_raise,neg_add_cancel_left]

theorem b_back (X : Q.Obj) (n : ℤ) (z : S.terms X (n+1)) (i : ℕ) :
    S.b i X n (S.back X n z i) =
      ((S.cell (i+1)).i.atObj X).app (n+1) (((S.cell (i+1)).r X).app (n+1) (z (i+1))) := by
  rw [b_eq,back_eq,(S.step i).raise_lower]

theorem retraction (X : Q.Obj) (n : ℤ) (z : S.terms X (n+1)) :
    S.d X n (S.back X n z) + S.back X (n+1) (S.d X (n+1) z) =
      z - S.enter X (n+1) ((S.read X).app (n+1) z) := by
  funext i
  change S.d X n (S.back X n z) i + S.back X (n+1) (S.d X (n+1) z) i =
    z i - S.enter X (n+1) ((S.read X).app (n+1) z) i
  cases i with
  | zero => rw [d_zero,back_d,enter_zero];rfl
  | succ i =>
    rw [d_succ,enter_succ,sub_zero,
      add_right_comm _ _ (S.back X (n+1) (S.d X (n+1) z) (i+1)),back_d,b_back,sub_add_cancel]

theorem quasi : S.unit.QuasiIso := by
  intro X
  constructor
  · intro n z hz
    refine ⟨(S.read X).app (n+1) z,by rw [(S.read X).comm,hz,map_zero],S.back X n z,?_⟩
    have h := S.retraction X n z
    change S.d X (n+1) z = 0 at hz
    rw [hz,map_zero,add_zero] at h
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h.symm).symm
  · rintro n x _ ⟨w,hw⟩
    exact ⟨(S.read X).app n w,by rw [(S.read X).comm,hw,read_unit]⟩

#print axioms retraction
#print axioms quasi
end Cobar
end
end HigherReconstruction.DiagonalEnriched
