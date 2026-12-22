import HigherReconstruction.HHSemiTower
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Left semi-free approximation, V: finite-dimensional derived Hom

Hom applied to each cell extension is exact by Mathlib's Yoneda
argument. Thus the target of restriction is finite. Injectivity of
restriction comes from a single ordinary t-structure orthogonality
input for the extremal truncation. Neither this injection nor any
finiteness of Ext is assumed. The case of negative p is included.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category ZeroObject
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

variable [HasZeroObject C] [Pretriangulated C]

variable (k : Type*) [Field k] [Linear k C]

theorem yonedaExact (T : Triangle C) (hT : T ∈ distTriang C) (Y : C) :
    LinearMap.range (Linear.leftComp k Y T.mor₂) =
      LinearMap.ker (Linear.leftComp k Y T.mor₁) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    change T.mor₁ ≫ T.mor₂ ≫ g = 0
    rw [← assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]
  · intro h
    obtain ⟨g,hg⟩ := T.yoneda_exact₂ hT f h
    exact ⟨g,hg.symm⟩

theorem finite_hom_triangle (T : Triangle C) (hT : T ∈ distTriang C) (Y : C)
    (hX : Module.Finite k (T.obj₁ ⟶ Y)) (hZ : Module.Finite k (T.obj₃ ⟶ Y)) :
    Module.Finite k (T.obj₂ ⟶ Y) := by
  haveI := isNoetherian_of_range_eq_ker _ _ (yonedaExact k T hT Y)
  infer_instance

theorem restrict_injective (T : Triangle C) (hT : T ∈ distTriang C) (Y : C)
    (hZ : Subsingleton (T.obj₃ ⟶ Y)) :
    Function.Injective (Linear.leftComp k Y T.mor₁) := by
  apply LinearMap.ker_eq_bot.mp
  rw [← yonedaExact k T hT Y]
  apply le_bot_iff.mp
  rintro _ ⟨f,rfl⟩
  rw [hZ.elim f 0,map_zero]
  exact Submodule.zero_mem _

def restrict_cells (Q : C) (j : ℤ) (r : ℕ) (Y : C) :
    (cell Q j r ⟶ Y) →ₗ[k] (Fin r → (Q⟦-j⟧ ⟶ Y)) :=
  LinearMap.pi fun a => Linear.leftComp k Y (biproduct.ι (fun _ : Fin r => Q⟦-j⟧) a)

theorem restrict_cells_inj (Q : C) (j : ℤ) (r : ℕ) (Y : C) :
    Function.Injective (restrict_cells k Q j r Y) := by
  intro f g h
  exact biproduct.hom_ext' f g fun a => congrFun h a

theorem finite_hom_cells {n : ℕ} {P : C} (hp : Cellular Q n P) (Y : C)
    (h : ∀ j : ℤ, Module.Finite k (Q⟦-j⟧ ⟶ Y)) : Module.Finite k (P ⟶ Y) := by
  induction hp with
  | zero =>
    haveI : Subsingleton ((0:C) ⟶ Y) := ⟨fun f g => (isZero_zero C).eq_of_src f g⟩
    infer_instance
  | @step n P P' prev r m d δ ext ih =>
    haveI := h (-(n:ℤ))
    exact finite_hom_triangle k _ ext Y ih
      (Module.Finite.of_injective (restrict_cells k Q (-(n:ℤ)) r Y)
        (restrict_cells_inj k Q (-(n:ℤ)) r Y))

/-- The usual cohomological t-structure orthogonality
D^{≤j} ⟂ D^{≥j+1}, expressed with our represented cohomology. -/
def Orthogonal : Prop :=
  ∀ (X Y : C) (j : ℤ), bounded ρ X j → (∀ i, i ≤ j → Subsingleton (H ρ i Y)) →
    Subsingleton (X ⟶ Y)

def Heart (T : C) := ∀ i : ℤ, i ≠ 0 → Subsingleton (H ρ i T)

variable [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)]

omit [HasZeroObject C] [Pretriangulated C] in
theorem finite_target (T : C) (ht : Heart ρ T)
    (ht₀ : Module.Finite k (H ρ 0 T)) (p j : ℤ) :
    Module.Finite k (Q⟦-j⟧ ⟶ T⟦p⟧) := by
  haveI : Module.Finite k (H ρ (j+p) T) := by
    by_cases e : j+p=0
    · rw [e]; exact ht₀
    · haveI := ht _ e
      infer_instance
  exact Module.Finite.of_injective (transferK ρ k j p T) (transfer_inj ρ j p T)

variable [IsTriangulated C] [IsNoetherianRing R]
    (hq : coherent ρ Q) (bq : bounded ρ Q 0) (ortho : Orthogonal ρ)
    (S T : C) (hs : coherent ρ S) (bs : bounded ρ S 0)
    (ht : Heart ρ T) (ht₀ : Module.Finite k (H ρ 0 T))
include hq bq ortho hs bs ht ht₀

/-- The restriction map, not just existence of an abstract injection. -/
theorem finite_restriction (p : ℕ) :
    ∃ (P : C) (a : P ⟶ S), Cellular Q (p+1) P ∧
      Function.Injective (Linear.leftComp k (T⟦(p:ℤ)⟧) a) ∧
      Module.Finite k (P ⟶ T⟦(p:ℤ)⟧) := by
  obtain ⟨P,X,a,b,c,dist,hp,_,van⟩ := approximation ρ S hq bq hs bs p
  have hz : Subsingleton (X ⟶ T⟦(p:ℤ)⟧) :=
    ortho X _ (-(p:ℤ)-1) (fun i hi => van i (by omega))
      (fun i hi => subsingleton_transfer ρ T i (p:ℤ) (ht _ (by omega)))
  exact ⟨P,a,hp,restrict_injective k _ dist _ hz,
    finite_hom_cells k hp _ (finite_target ρ k T ht ht₀ _)⟩

theorem finite_left (p : ℤ) : Module.Finite k (S ⟶ T⟦p⟧) := by
  by_cases he : p < 0
  · haveI := ortho S (T⟦p⟧) 0 bs fun i hi =>
      subsingleton_transfer ρ T i p (ht _ (by omega))
    infer_instance
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
    obtain ⟨P,a,_,inj,fin⟩ := finite_restriction ρ k hq bq ortho S T hs bs ht ht₀ n
    exact Module.Finite.of_injective (Linear.leftComp k _ a) inj

end
end HigherReconstruction.HHSemi
