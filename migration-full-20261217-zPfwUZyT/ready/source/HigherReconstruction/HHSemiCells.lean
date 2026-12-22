import HigherReconstruction.HHSemiRepresentable

/-!
# Left semi-free approximation, II: one actual finite attachment

At level j, finite generation of H^j(X) gives a finite family of actual
arrows Q[-j] ⟶ X. Its biproduct descent is the attaching map. The long
exact sequence gives both finiteness of every cohomology of the cone and
the strict improvement of the cutoff; no noetherianity of the right
module structure and no assumption on the new syzygies is used.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

variable [HasZeroObject C] [Pretriangulated C]


abbrev cell (Q : C) (j : ℤ) (r : ℕ) := ⨁ (fun _ : Fin r => Q⟦-j⟧)

def bounded (X : C) (j : ℤ) := ∀ i : ℤ, j < i → Subsingleton (H ρ i X)
def coherent (X : C) := ∀ i : ℤ, Module.Finite R (H ρ i X)

omit [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [HasZeroObject C] [Pretriangulated C] in
theorem subsingleton_transfer (X : C) (i p : ℤ) (h : Subsingleton (H ρ (i+p) X)) :
    Subsingleton (H ρ i (X⟦p⟧)) :=
  ⟨fun _ _ => transfer_inj ρ i p X (h.elim _ _)⟩

def cellCoordinates (i j : ℤ) (r : ℕ) :
    H ρ i (cell Q j r) →ₗ[R] (Fin r → H ρ i (Q⟦-j⟧)) :=
  LinearMap.pi fun a => hMap ρ i (biproduct.π (fun _ : Fin r => Q⟦-j⟧) a)

theorem cellCoordinates_inj (i j : ℤ) (r : ℕ) :
    Function.Injective (cellCoordinates ρ i j r) := by
  intro f g h
  exact biproduct.hom_ext f g fun a => congrFun h a

theorem cell_bounded (j : ℤ) (r : ℕ) (hq : bounded ρ Q 0) :
    bounded ρ (cell Q j r) j := by
  intro i hi
  have h := subsingleton_transfer ρ Q i (-j) (hq _ (by omega))
  exact ⟨fun _ _ => cellCoordinates_inj ρ i j r (funext fun _ => h.elim _ _)⟩

theorem cell_coherent [IsNoetherianRing R] (j : ℤ) (r : ℕ) (hq : coherent ρ Q) :
    coherent ρ (cell Q j r) := by
  intro i
  haveI := hq (i + -j)
  haveI : Module.Finite R (H ρ i (Q⟦-j⟧)) :=
    Module.Finite.of_injective (transferR ρ i (-j) Q) (transfer_inj ρ i (-j) Q)
  exact Module.Finite.of_injective (cellCoordinates ρ i j r) (cellCoordinates_inj ρ i j r)

theorem cell_cover (X : C) (j : ℤ) (h : Module.Finite R (H ρ j X)) :
    ∃ (r : ℕ) (f : cell Q j r ⟶ X), Function.Surjective (hMap ρ j f) := by
  obtain ⟨r,s,hs⟩ := Module.Finite.exists_fin (R:=R) (M:=H ρ j X)
  let f : cell Q j r ⟶ X := biproduct.desc s
  refine ⟨r,f,LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact ⟨biproduct.ι (fun _ : Fin r => Q⟦-j⟧) a, biproduct.ι_desc s a⟩

theorem cone_coherent [IsNoetherianRing R] (T : Triangle C) (ht : T ∈ distTriang C)
    (h₁ : coherent ρ T.obj₁) (h₂ : coherent ρ T.obj₂) :
    coherent ρ T.obj₃ := by
  intro i
  haveI := h₁ (i+1)
  exact hFinite ρ T.rotate (rot_of_distTriang _ ht) i (h₂ i)
    (Module.Finite.of_injective (transferR ρ i 1 T.obj₁) (transfer_inj ρ i 1 T.obj₁))

theorem cone_bounded (T : Triangle C) (ht : T ∈ distTriang C)
    (j : ℤ) (h₁ : bounded ρ T.obj₁ j) (h₂ : bounded ρ T.obj₂ j)
    (surj : Function.Surjective (hMap ρ j T.mor₁)) :
    bounded ρ T.obj₃ (j-1) := by
  intro i hi
  have zero : ∀ z : H ρ i T.obj₃, z = 0 := by
    intro z
    have hz : z ≫ T.mor₃ = 0 := (subsingleton_transfer ρ _ i 1 (h₁ _ (by omega))).elim _ _
    obtain ⟨x,hx⟩ := T.coyoneda_exact₃ ht z hz
    rw [hx]
    rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl|hl
    · obtain ⟨y,rfl⟩ := surj x
      change (y ≫ T.mor₁) ≫ T.mor₂ = 0
      rw [assoc,comp_distTriang_mor_zero₁₂ _ ht,comp_zero]
    · rw [(h₂ _ hl).elim x 0,zero_comp]
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem attach [IsNoetherianRing R] (hq : coherent ρ Q) (bq : bounded ρ Q 0)
    (X : C) (j : ℤ) (hx : coherent ρ X) (bx : bounded ρ X j) :
    ∃ (r : ℕ) (Y : C) (f : cell Q j r ⟶ X) (u : X ⟶ Y) (v : Y ⟶ (cell Q j r)⟦(1:ℤ)⟧),
      Triangle.mk f u v ∈ distTriang C ∧ Function.Surjective (hMap ρ j f) ∧
      coherent ρ Y ∧ bounded ρ Y (j-1) := by
  obtain ⟨r,f,hf⟩ := cell_cover ρ X j (hx j)
  obtain ⟨Y,u,v,h⟩ := distinguished_cocone_triangle f
  exact ⟨r,Y,f,u,v,h,hf,cone_coherent ρ _ h (cell_coherent ρ j r hq) hx,
    cone_bounded ρ _ h j (cell_bounded ρ j r bq) bx hf⟩

end
end HigherReconstruction.HHSemi
