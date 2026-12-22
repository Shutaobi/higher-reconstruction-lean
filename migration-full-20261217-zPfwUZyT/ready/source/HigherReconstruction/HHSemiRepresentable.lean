import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Algebra.Opposite

/-!
# Left semi-free approximation, I: representable cohomology

Take H^i(X) literally to mean Hom(Q[-i],X). In the intended derived
category of left dg Q-modules, R = H^0(Q) acts by precomposition with
right multiplication on Q. No finiteness is asserted of the ring R over
k. The compatible R-action, cohomological exactness and shift comparison
below are constructed from the action on the generator Q itself.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)


abbrev H (_ρ : R →+* (End Q)ᵐᵒᵖ) (i : ℤ) (X : C) := Q⟦-i⟧ ⟶ X

instance hModule (i : ℤ) (X : C) : Module R (H ρ i X) where
  smul r f := (ρ r).unop⟦-i⟧' ≫ f
  one_smul f := by
    change (ρ 1).unop⟦-i⟧' ≫ f = f
    rw [map_one, MulOpposite.unop_one, End.one_def, CategoryTheory.Functor.map_id, id_comp]
  mul_smul a b f := by
    change (ρ (a*b)).unop⟦-i⟧' ≫ f = (ρ a).unop⟦-i⟧' ≫ (ρ b).unop⟦-i⟧' ≫ f
    rw [map_mul, MulOpposite.unop_mul, End.mul_def, Functor.map_comp, assoc]
  smul_add r f g := comp_add _ _ _ _ _ _
  smul_zero r := comp_zero
  add_smul a b f := by
    change (ρ (a+b)).unop⟦-i⟧' ≫ f = (ρ a).unop⟦-i⟧' ≫ f + (ρ b).unop⟦-i⟧' ≫ f
    rw [map_add, MulOpposite.unop_add, Functor.map_add, add_comp]
  zero_smul f := by
    change (ρ 0).unop⟦-i⟧' ≫ f = 0
    rw [map_zero, MulOpposite.unop_zero, Functor.map_zero, zero_comp]

def hMap (i : ℤ) {X Y : C} (u : X ⟶ Y) : H ρ i X →ₗ[R] H ρ i Y where
  toFun f := f ≫ u
  map_add' _ _ := add_comp _ _ _ _ _ _
  map_smul' _ _ := assoc _ _ _

def transfer (i p : ℤ) (X : C) (f : H ρ i (X⟦p⟧)) : H ρ (i+p) X :=
  (shiftFunctorAdd' C (-i) (-p) (-(i+p)) (by omega)).hom.app Q ≫
    f⟦-p⟧' ≫ (shiftFunctorCompIsoId C p (-p) (add_neg_cancel p)).hom.app X

omit [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] in
theorem transfer_inj (i p : ℤ) (X : C) : Function.Injective (transfer ρ i p X) := by
  intro f g h
  unfold transfer at h
  rw [cancel_epi, cancel_mono] at h
  exact (shiftFunctor C (-p)).map_injective h

def transferR (i p : ℤ) (X : C) : H ρ i (X⟦p⟧) →ₗ[R] H ρ (i+p) X where
  toFun := transfer ρ i p X
  map_add' f g := by simp [transfer]
  map_smul' r f := by
    change transfer ρ i p X ((ρ r).unop⟦-i⟧' ≫ f) =
      (ρ r).unop⟦-(i+p)⟧' ≫ transfer ρ i p X f
    let e := shiftFunctorAdd' C (-i) (-p) (-(i+p)) (by omega)
    have nat : (ρ r).unop⟦-(i+p)⟧' ≫ e.hom.app Q =
        e.hom.app Q ≫ (ρ r).unop⟦-i⟧'⟦-p⟧' := e.hom.naturality (ρ r).unop
    unfold transfer
    rw [Functor.map_comp, ←assoc ((ρ r).unop⟦-(i+p)⟧'), nat, assoc, assoc]

def transferK (k : Type*) [Field k] [Linear k C]
    [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)] (i p : ℤ) (X : C) :
    H ρ i (X⟦p⟧) →ₗ[k] H ρ (i+p) X where
  toFun := transfer ρ i p X
  map_add' f g := by simp [transfer]
  map_smul' r f := by simp [transfer]

variable [HasZeroObject C] [Pretriangulated C]

theorem hExact (T : Triangle C) (hT : T ∈ distTriang C) (i : ℤ) :
    LinearMap.range (hMap ρ i T.mor₁) = LinearMap.ker (hMap ρ i T.mor₂) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    change (g ≫ T.mor₁) ≫ T.mor₂ = 0
    rw [assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  · intro h
    obtain ⟨g,hg⟩ := T.coyoneda_exact₂ hT f h
    exact ⟨g,hg.symm⟩

theorem hFinite [IsNoetherianRing R] (T : Triangle C) (hT : T ∈ distTriang C) (i : ℤ)
    (hX : Module.Finite R (H ρ i T.obj₁)) (hZ : Module.Finite R (H ρ i T.obj₃)) :
    Module.Finite R (H ρ i T.obj₂) := by
  haveI := isNoetherian_of_range_eq_ker _ _ (hExact ρ T hT i)
  infer_instance

end
end HigherReconstruction.HHSemi
