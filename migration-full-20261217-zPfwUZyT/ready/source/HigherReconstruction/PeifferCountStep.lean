import HigherReconstruction.PeifferCountPresented
import HigherReconstruction.PeifferCountReadClasses
import HigherReconstruction.PeifferCountKeller
/-!
# The two original-field inputs without any power-series or path terms

Kadeishvili on a given basis (Keller §3.3); composition and homotopy
inversion on a *single* strict quasi-isomorphism (§§3.4, 3.7(b)).
The path induction, including arbitrary frames of intermediate vertices,
is part of the proof. There is no base-change input.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect Characteristic.Unfold DiagonalEnriched
open scoped Classical
universe u w
variable {k : Type u} [Field k] 
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 200000

open DiagonalTower DiagonalWeights PointRecovery.Morita DiagonalClasses


/-- Kadeishvili's minimal model on given degreewise cohomology coordinates.
Only the case finite in each degree will be used. -/
def Kadeishvili (k : Type u) [Field k] : Prop :=
  ∀ {D : DiagonalDGA.Algebra.{u,w} k} {A : Type w} {g : A → ℤ} {r : Ops k A},
    Presented D g r → ∀ (J : ℤ → Type) [∀ n, Fintype (J n)],
      (∀ n, H D.c n ≃ₗ[k] (J n → k)) →
      ∃ m : Ops k (Sigma J), Minimal (susp J) m ∧ Nonempty (ToTarget (susp J) m g r)

/-- A strict quasi-isomorphism gives transport in either direction,
by composition and by a quasi-inverse, with the same minimal source.
No comparison of *different* minimal sources is assumed here. -/
def Crossing (k : Type u) [Field k] : Prop :=
  ∀ {D E : DiagonalDGA.Algebra.{u,w} k} {A B : Type w} {g : A → ℤ} {h : B → ℤ}
    {r : Ops k A} {s : Ops k B},
    Presented D g r → Presented E h s →
    ∀ (f : DiagonalDGA.Morphism (RingHom.id k) D E), Quasi f.f →
    ∀ {L : Type} {i : L → ℤ} {m : Ops k L}, Plain i m →
      (Nonempty (ToTarget i m g r) ↔ Nonempty (ToTarget i m h s))

theorem Crossing.path (q : Crossing.{u,w} k) {D E : DiagonalDGA.Algebra.{u,w} k}
    (p : Zigzag D E) {L : Type} {i : L → ℤ} {m : Ops k L} (z : Plain i m)
    {A B : Type w} {g : A → ℤ} {h : B → ℤ} {r : Ops k A} {s : Ops k B}
    (u : Presented D g r) (v : Presented E h s) :
    Nonempty (ToTarget i m g r) ↔ Nonempty (ToTarget i m h s) := by
  induction p generalizing A B with
  | right f hf => exact q u v f hf z
  | symm _ ih => exact (ih v u).symm
  | @trans X Y Z _ _ ih ik =>
    let c := HomogeneousFrame.presented Y
    exact (ih u c).trans (ik c v)

#print axioms Crossing.path

end HigherReconstruction.ContactDescent.Small.Bridge

