import HigherReconstruction.DiagonalOrthogonal
import HigherReconstruction.DiagonalEnrichedLeibniz

/-! # Reading the two components of a right-linear null-homotopy -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}


def forNext {B : ℤ → Sort*} (g : ∀ n : ℤ, B (n+1)) (q : ℤ) : B q :=
  (show q-1+1=q by omega) ▸ g (q-1)

theorem forNext_eq {B : ℤ → Sort*} (g : ∀ n : ℤ, B (n+1)) (q : ℤ) :
    forNext g (q+1) = g q := by
  unfold forNext
  suffices ∀ m, ∀ h : m+1=q+1, (h ▸ g m : B (q+1)) = g q from this _ _
  intro m h
  obtain rfl : m=q := by omega
  rfl

structure Solution (r : Natural P N) (p : Natural M N) where
  lift : Natural P M
  H : ∀ X n, (P.c X).X (n+1) →ₗ[Λ] (N.c X).X n
  eqn : ∀ X n x, (r.atObj X).app (n+1) x -
    (p.atObj X).app (n+1) ((lift.atObj X).app (n+1) x) =
    (N.c X).d n (H X n x) + H X (n+1) ((P.c X).d (n+1) x)
  natural : ∀ {X Z} {n q t : ℤ} (e : n+q=t) (g : (Q.arrows X Z).X q) x,
    H X t (P.act (n+1) q (t+1) (shifted e) g x) = N.act n q t e g (H Z n x)

namespace Solution
variable {r : Natural P N} {p : Natural M N}
variable (v : (maps P (coneOf p)).X (-1))

def part (X : Q.Obj) (n : ℤ) :=
  v.val X (n+1) n ⟨show -1+(n+1)=n by omega⟩

def candidate (X : Q.Obj) (q : ℤ) : (P.c X).X q →ₗ[Λ] (M.c X).X q :=
  forNext (B:=fun q => (P.c X).X q →ₗ[Λ] (M.c X).X q)
    (fun n => (LinearMap.snd Λ ((N.c X).X n) ((M.c X).X (n+1))).comp (part v X n)) q

theorem candidate_eq (X : Q.Obj) (n : ℤ) (x : (P.c X).X (n+1)) :
    candidate v X (n+1) x = (part v X n x).2 := by
  rw [candidate,forNext_eq]
  rfl

variable (hv : (maps P (coneOf p)).d (-1) v = closedMap ((Cells.fst p).comp r))

include hv in
theorem equation (X : Q.Obj) (n : ℤ) (x : (P.c X).X (n+1)) :
    ((coneOf p).c X).d n (part v X n x) + part v X (n+1) ((P.c X).d (n+1) x) =
      ((r.atObj X).app (n+1) x,0) := by
  have h := maps_d v X (show -1+(n+1)=n by omega) x
  rw [hv,twist,if_neg (by decide : ¬(-1:ℤ)%2=0),sub_neg_eq_add] at h
  exact h.symm

include hv in
theorem candidate_comm (X : Q.Obj) (q : ℤ) (x : (P.c X).X q) :
    (M.c X).d q (candidate v X q x) = candidate v X (q+1) ((P.c X).d q x) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ,q=n+1 := ⟨q-1,by omega⟩
  rw [candidate_eq,candidate_eq]
  exact (neg_add_eq_zero.mp (congrArg Prod.snd (equation v hv X n x)))

def ofNull (hv : (maps P (coneOf p)).d (-1) v = closedMap ((Cells.fst p).comp r)) :
    Solution r p where
  lift := {
    atObj X := {app := candidate v X,comm := candidate_comm v hv X}
    natural {X Z} n q t e g x := by
      obtain ⟨a,rfl⟩ : ∃ a : ℤ,n=a+1 := ⟨n-1,by omega⟩
      obtain ⟨rfl⟩ : a+q+1=t := by omega
      rw [candidate_eq,candidate_eq]
      exact congrArg Prod.snd (v.property e (show -1+(a+1)=a by omega)
        (show -1+(a+q+1)=a+q by omega) rfl g x) }
  H X n := (LinearMap.fst Λ ((N.c X).X n) ((M.c X).X (n+1))).comp (part v X n)
  eqn X n x := by
    change (r.atObj X).app (n+1) x - (p.atObj X).app (n+1) (candidate v X (n+1) x) =
      (N.c X).d n (part v X n x).1 + (part v X (n+1) ((P.c X).d (n+1) x)).1
    have e : (N.c X).d n (part v X n x).1 + (p.atObj X).app (n+1) (part v X n x).2 +
        (part v X (n+1) ((P.c X).d (n+1) x)).1 = (r.atObj X).app (n+1) x :=
      congrArg Prod.fst (equation v hv X n x)
    rw [candidate_eq,← e]
    abel
  natural {X Z} n q t e g x :=
    congrArg Prod.fst (v.property (shifted e) (show -1+(n+1)=n by omega)
      (show -1+(t+1)=t by omega) e g x)

#print axioms ofNull
end Solution
end
end HigherReconstruction.DiagonalEnriched
