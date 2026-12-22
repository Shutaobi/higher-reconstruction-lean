import HigherReconstruction.DiagonalBRTVBoundedCoh
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Iso

/-! Acyclic bounded coherent complexes land in the inverse image of the
affine perfect objects under the actual first localization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Chain Quasi)
open CategoryTheory
universe u v w
variable {R : Type u} [CommRing R]

private theorem emptyTuple_zero (x : Fin 0 → R) : x = 0 :=
  funext fun i => Fin.elim0 i

/-- The literal zero bounded coherent complex before localization. -/
def zeroComplex (R : Type u) [CommRing R] : BoundedCoh R where
  cochain := {
    X := fun _ => Fin 0 → R
    d := fun _ => 0
    dd := by intros; simp }
  finiteTerm := fun _ => Module.Finite.of_surjective (0 : R →ₗ[R] (Fin 0 → R))
    (fun y => ⟨0, by simpa only [LinearMap.zero_apply] using (emptyTuple_zero y).symm⟩)
  lower := 0
  upper := 0
  outside := fun _ _ => ⟨fun _ _ => funext fun i => Fin.elim0 i⟩

/-- Exact at every integer degree, with the native Quasi indexing. -/
def Acyclic (A : BoundedCoh R) : Prop :=
  ∀ i (x : A.cochain.X (i+1)), A.cochain.d (i+1) x = 0 →
    ∃ y : A.cochain.X i, A.cochain.d i y = x

def zeroTo (A : BoundedCoh R) : Chain (zeroComplex R).cochain A.cochain where
  app := fun _ => 0
  comm := by intros; simp

theorem quasi_zeroTo_iff (A : BoundedCoh R) : Quasi (zeroTo A) ↔ Acyclic A := by
  constructor
  · intro h i x hx
    obtain ⟨_, _, y, hy⟩ := h.lift i x hx
    exact ⟨y, by simpa only [zeroTo, LinearMap.zero_apply, zero_add] using hy⟩
  · intro h
    constructor
    · intro i x hx
      obtain ⟨y, hy⟩ := h i x hx
      exact ⟨0, map_zero _, y, by simpa only [map_zero, zero_add] using hy⟩
    · intro i x _ _
      exact ⟨0, (map_zero _).trans (emptyTuple_zero x).symm⟩

/-- The terms are finite by the BoundedCoh carrier. -/
def IsStrictlyPerfect (A : BoundedCoh R) : Prop :=
  ∀ i, Module.Projective R (A.cochain.X i)

theorem zeroComplex_strictlyPerfect : IsStrictlyPerfect (zeroComplex R) := by
  intro i
  change Module.Projective R (Fin 0 → R)
  refine ⟨⟨0, ?_⟩⟩
  intro x
  exact (emptyTuple_zero _).trans (emptyTuple_zero x).symm

variable {D : Type v} [Category.{w} D]

/-- The affine perfect objects in the first quotient, as the essential
image of bounded complexes of finite projectives. -/
def PerfectImage (qAcObj : BoundedCoh R → D) (X : D) : Prop :=
  ∃ P, IsStrictlyPerfect P ∧ Nonempty (qAcObj P ≅ X)

def perfPreimage (qAcObj : BoundedCoh R → D) (A : BoundedCoh R) : Prop :=
  PerfectImage qAcObj (qAcObj A)

/-- Only inversion of the literal zero-to-A quasi-isomorphism is used. -/
theorem acyclic_mem_perfPreimage
    (qAcObj : BoundedCoh R → D)
    (qAcChain : ∀ A B : BoundedCoh R,
      Chain A.cochain B.cochain → (qAcObj A ⟶ qAcObj B))
    (invertsZeroTo : ∀ A, Quasi (zeroTo A) →
      IsIso (qAcChain (zeroComplex R) A (zeroTo A)))
    (A : BoundedCoh R) (hA : Acyclic A) : perfPreimage qAcObj A := by
  letI : IsIso (qAcChain (zeroComplex R) A (zeroTo A)) :=
    invertsZeroTo A ((quasi_zeroTo_iff A).2 hA)
  exact ⟨zeroComplex R, zeroComplex_strictlyPerfect,
    ⟨asIso (qAcChain (zeroComplex R) A (zeroTo A))⟩⟩

#print axioms quasi_zeroTo_iff
#print axioms zeroComplex_strictlyPerfect
#print axioms acyclic_mem_perfPreimage
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
