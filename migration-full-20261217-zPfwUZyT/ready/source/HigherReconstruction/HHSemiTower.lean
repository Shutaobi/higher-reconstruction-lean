import HigherReconstruction.HHSemiOctahedron

/-!
# Left semi-free approximation, IV: through degree −p inclusive

A witness records each map, its actual distinguished triangle, its
surjection on the current top cohomology and the commuting extension of
the fibres. It is permitted to attach zero generators at a missed degree.
After p+1 steps, the residual term is bounded above by −p−1, not −p.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category ZeroObject
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

variable [HasZeroObject C] [Pretriangulated C]


inductive Cellular (Q : C) : ℕ → C → Prop where
  | zero : Cellular Q 0 0
  | step {n : ℕ} {P P' : C} (prev : Cellular Q n P) (r : ℕ)
      (m : P ⟶ P') (d : P' ⟶ cell Q (-(n:ℤ)) r) (δ : cell Q (-(n:ℤ)) r ⟶ P⟦(1:ℤ)⟧)
      (ext : Triangle.mk m d δ ∈ distTriang C) : Cellular Q (n+1) P'

inductive Tower (S : C) :
    ℕ → ∀ P X : C, (P ⟶ S) → (S ⟶ X) → (X ⟶ P⟦(1:ℤ)⟧) → Prop where
  | start : Tower S 0 0 S 0 (𝟙 S) 0
  | step {n : ℕ} {P X P' Y : C} {a : P ⟶ S} {b : S ⟶ X} {c : X ⟶ P⟦(1:ℤ)⟧}
      (prev : Tower S n P X a b c) (r : ℕ)
      (f : cell Q (-(n:ℤ)) r ⟶ X) (u : X ⟶ Y) (v : Y ⟶ (cell Q (-(n:ℤ)) r)⟦(1:ℤ)⟧)
      (cone : Triangle.mk f u v ∈ distTriang C) (surj : Function.Surjective (hMap ρ (-(n:ℤ)) f))
      (a' : P' ⟶ S) (c' : Y ⟶ P'⟦(1:ℤ)⟧)
      (m : P ⟶ P') (d : P' ⟶ cell Q (-(n:ℤ)) r) (δ : cell Q (-(n:ℤ)) r ⟶ P⟦(1:ℤ)⟧)
      (fibre : Triangle.mk a' (b ≫ u) c' ∈ distTriang C)
      (ext : Triangle.mk m d δ ∈ distTriang C) (comm : m ≫ a' = a) :
      Tower S (n+1) P' Y a' (b ≫ u) c'

namespace Tower
variable {ρ} {S P X : C} {n : ℕ} {a : P ⟶ S} {b : S ⟶ X} {c : X ⟶ P⟦(1:ℤ)⟧}
    (t : Tower ρ S n P X a b c)
include t

theorem triangle : Triangle.mk a b c ∈ distTriang C := by
  cases t with
  | start => exact contractible_distinguished₁ S
  | step => assumption

theorem cells : Cellular Q n P := by
  induction t with
  | start => exact .zero
  | step prev r f u v cone surj a' c' m d δ fibre ext comm ih =>
    exact .step ih r m d δ ext

theorem cutoff (bq : bounded ρ Q 0) (bs : bounded ρ S 0) : bounded ρ X (-(n:ℤ)) := by
  induction t with
  | start => simpa using bs
  | @step n _ _ _ _ _ _ _ prev r f u v cone surj a' c' m d δ fibre ext comm ih =>
    rw [show -((n+1:ℕ):ℤ) = -(n:ℤ)-1 by omega]
    exact cone_bounded ρ _ cone _ (cell_bounded ρ _ r bq) ih surj

theorem finite [IsNoetherianRing R] (hq : coherent ρ Q) (hs : coherent ρ S) : coherent ρ X := by
  induction t with
  | start => exact hs
  | step prev r f u v cone surj a' c' m d δ fibre ext comm ih =>
    exact cone_coherent ρ _ cone (cell_coherent ρ _ r hq) ih

end Tower

variable [IsTriangulated C] [IsNoetherianRing R] (S : C)
    (hq : coherent ρ Q) (bq : bounded ρ Q 0) (hs : coherent ρ S) (bs : bounded ρ S 0)
include hq bq hs bs

theorem build (n : ℕ) :
    ∃ (P X : C) (a : P ⟶ S) (b : S ⟶ X) (c : X ⟶ P⟦(1:ℤ)⟧), Tower ρ S n P X a b c := by
  induction n with
  | zero => exact ⟨0,S,0,𝟙 S,0,.start⟩
  | succ n ih =>
    obtain ⟨P,X,a,b,c,t⟩ := ih
    obtain ⟨r,Y,f,u,v,cone,surj,_,_⟩ :=
      attach ρ hq bq X (-(n:ℤ)) (t.finite hq hs) (t.cutoff bq bs)
    obtain ⟨P',a',c',m,d,δ,fibre,ext,comm⟩ := extend_fibre t.triangle cone
    exact ⟨P',Y,a',b ≫ u,c',.step t r f u v cone surj a' c' m d δ fibre ext comm⟩

theorem approximation (p : ℕ) :
    ∃ (P X : C) (a : P ⟶ S) (b : S ⟶ X) (c : X ⟶ P⟦(1:ℤ)⟧),
      Triangle.mk a b c ∈ distTriang C ∧ Cellular Q (p+1) P ∧
      coherent ρ X ∧ (∀ i : ℤ, -(p:ℤ) ≤ i → Subsingleton (H ρ i X)) := by
  obtain ⟨P,X,a,b,c,t⟩ := build ρ S hq bq hs bs (p+1)
  exact ⟨P,X,a,b,c,t.triangle,t.cells,t.finite hq hs,fun i hi => t.cutoff bq bs i (by omega)⟩

end
end HigherReconstruction.HHSemi
