import HigherReconstruction.DiagonalCobarStep

/-! # Iteration and the square-zero connecting differential -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

structure Cobar (Q : Source.{u,v,0} Λ) where
  base : ℕ → ModuleR Q
  cell : ∀ i, Injection (base i)
  step : ∀ i, Step (cell i) (base (i+1))

namespace Cobar
variable (s : Supply Q) (M : ModuleR Q)

def stages : ℕ → ModuleR Q
  | 0 => M
  | i+1 => Lower.module (s (stages i)).coker

def build : Cobar Q where
  base := stages s M
  cell i := s (stages s M i)
  step i := (s (stages s M i)).advance

variable (S : Cobar Q)
abbrev col (i : ℕ) := (S.cell i).J

def b (i : ℕ) (X : Q.Obj) (n : ℤ) :
    ((S.col i).c X).X n →ₗ[Λ] ((S.col (i+1)).c X).X (n+1) :=
  (((S.cell (i+1)).i.atObj X).app (n+1)).comp ((S.step i).raise X n)

theorem b_eq (i : ℕ) (X : Q.Obj) (n : ℤ) (x : ((S.col i).c X).X n) :
    S.b i X n x = ((S.cell (i+1)).i.atObj X).app (n+1) ((S.step i).raise X n x) := rfl

theorem b_i (i : ℕ) (X : Q.Obj) (n : ℤ) (x : ((S.base i).c X).X n) :
    S.b i X n (((S.cell i).i.atObj X).app n x) = 0 := by
  rw [b_eq,(S.step i).raise_i,map_zero]

theorem b_sq (i : ℕ) (X : Q.Obj) (n : ℤ) (x : ((S.col i).c X).X n) :
    S.b (i+1) X (n+1) (S.b i X n x) = 0 := by
  rw [b_eq S i,S.b_i]

theorem b_d (i : ℕ) (X : Q.Obj) (n : ℤ) (x : ((S.col i).c X).X n) :
    ((S.col (i+1)).c X).d (n+1) (S.b i X n x) =
      -S.b i X (n+1) (((S.col i).c X).d n x) := by
  rw [b_eq,((S.cell (i+1)).i.atObj X).comm,(S.step i).raise_d,map_neg,b_eq]

theorem b_act (i : ℕ) {X Z : Q.Obj} (e : n+q=t) (g : (Q.arrows X Z).X q)
    (x : ((S.col i).c Z).X n) :
    S.b i X t ((S.col i).act n q t e g x) =
      (S.col (i+1)).act (n+1) q (t+1) (shifted e) g (S.b i Z n x) := by
  rw [b_eq,(S.step i).natural,(S.cell (i+1)).i.natural,b_eq]

#print axioms build
#print axioms b_sq
#print axioms b_d
end Cobar
end
end HigherReconstruction.DiagonalEnriched
