import HigherReconstruction.HBSlot
import HigherReconstruction.D5GeoCompletedChartExtracted

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q : Type u} [CommRing R] [Ring Γ] [Ring P]
  [Algebra R Γ] [Algebra R P] [AddCommGroup Q] [Module R Q]

theorem cutSandwichNatural22 (t : R) (ι : Γ →ₐ[R] P) (a b : Γ)
    (w : Mod t Γ) :
    cut t (sandwich R (ι a) (ι b)) (cut t ι.toLinearMap w) =
      cut t ι.toLinearMap (cut t (sandwich R a b) w) := by
  obtain ⟨y, rfl⟩ := onto t Γ w
  simp only [cut_apply, sand_apply, map_mul, AlgHom.toLinearMap_apply]

/-- The genuinely reduced global algebra block, *not* a locally defined
  McKay module, maps isomorphically to the actual central Cech column. -/
def globalFixedColumnEquiv22 (t : R) (ι : Γ →ₐ[R] P) (d : P →ₗ[R] Q)
    (zi : Function.Injective (cut t ι.toLinearMap))
    (zr : Function.Exact (cut t ι.toLinearMap) (cut t d))
    (a b : Γ) :
    LinearMap.ker (cut t (sandwich R a b) - LinearMap.id) ≃ₗ[R]
      column t d (ι a) (ι b) := by
  let F := LinearMap.ker (cut t (sandwich R a b) - LinearMap.id)
  let f : F →ₗ[R] column t d (ι a) (ι b) :=
    { toFun := fun x => ⟨cut t ι.toLinearMap x.val, by
        have h := x.property
        change cut t (sandwich R a b) x.val - x.val = 0 at h
        apply (column_mem _).mpr
        refine ⟨zr.apply_apply_eq_zero x.val, ?_⟩
        rw [cutSandwichNatural22, sub_eq_zero.mp h]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add (cut t ι.toLinearMap) x.val y.val
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact map_smul (cut t ι.toLinearMap) r x.val }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply zi
    exact congrArg (fun z : column t d (ι a) (ι b) => z.val) h
  · intro x
    obtain ⟨hcy, hfx⟩ := (column_mem x.val).mp x.property
    obtain ⟨w, hw⟩ := (zr x.val).mp hcy
    have hwfx : cut t (sandwich R a b) w = w := by
      apply zi
      calc
        _ = cut t (sandwich R (ι a) (ι b)) (cut t ι.toLinearMap w) :=
          (cutSandwichNatural22 t ι a b w).symm
        _ = cut t (sandwich R (ι a) (ι b)) x.val := congrArg _ hw
        _ = x.val := hfx
        _ = _ := hw.symm
    refine ⟨⟨w, ?_⟩, ?_⟩
    · change cut t (sandwich R a b) w - w = 0
      exact sub_eq_zero.mpr hwfx
    · apply Subtype.ext
      exact hw

#print axioms cutSandwichNatural22
#print axioms globalFixedColumnEquiv22
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl Cech
open scoped TensorProduct
universe u
variable {K U Z : Type u} [Field K] [CharZero K] {c : K}
variable [Algebra (Cartan K) (Base K)] [CommRing U] [Algebra (Cartan K) U]
  [CommRing Z] [Algebra (Surface c) Z] [Algebra U Z]
  {Γ E : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra U Γ] [IsScalarTower (Cartan K) U Γ]
  [Ring E] [Algebra (Cartan K) E] [Algebra U E] [IsScalarTower (Cartan K) U E]
  [Algebra (Surface c) (Base K ⊗[Cartan K] Γ)]
  [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Γ)]
  [Algebra (Surface c) (Base K ⊗[Cartan K] E)]
  [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] E)]
  (L : Square (Cartan K) (Base K) U (Surface c) Z)
  (hΓ : Original L Γ) (hE : Original L E) (i : Γ →ₐ[U] E)
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (Cartan K) (M n)]
  [∀ n, Module U (M n)] [∀ n, IsScalarTower (Cartan K) U (M n)]
  [∀ n, Module (Surface c) (Base K ⊗[Cartan K] M n)]
  [∀ n, IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] M n)]
  (hM : ∀ n, Original L (M n))
  (d₀ : E →ₗ[U] M 0) (d : ∀ n, M n →ₗ[U] M (n+1))
local notation "R₀" => Local.BaseRing c
local notation "β" => base R₀ (diskAugment L hΓ hE i)
-- The original front differential is written at each fully elaborated use site.
set_option synthInstance.maxHeartbeats 850000
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

/-- Uses the original universal chart and the same completed augmentation,
not an arbitrary completed/reduced exactness hypothesis. In the D5
application v is precisely (both c) composed with the chosen T.E. -/
def originalCartanColumn22
    (aug : Augmented (i.restrictScalars (Cartan K)).toLinearMap
      (d₀.restrictScalars (Cartan K)) (fun n => (d n).restrictScalars (Cartan K)))
    (bound : Bounded M) (terms : ∀ n, Module.Flat (Cartan K) (M n))
    (v : Option Moment.V → R₀ ⊗[Surface c] (Base K ⊗[Cartan K] Γ))
    (k : Moment.V) :
    LinearMap.ker (Time.cut (Local.time c) (Time.sandwich R₀ (v (some k)) (v none)) - LinearMap.id)
      ≃ₗ[R₀] Time.column (Local.time c) ((diskRestriction L hE (hM 0) d₀).baseChange R₀) (β (v (some k))) (β (v none)) := by
  letI := Affine.flat c
  letI := terms
  have ac := completed_same_complex L hΓ hE i hM d₀ d R₀ aug bound terms
  have front := Cech.retyped ac
  have r₀ := Time.slots (M 0) (Time.align (c:=c) (M 0))
  have r₁ := Time.slots (M 1) (Time.align (c:=c) (M 1))
  exact Time.globalFixedColumnEquiv22 (Local.time c) β ((diskRestriction L hE (hM 0) d₀).baseChange R₀)
    (Time.inject_cut (t:=Local.time c) front.inject front.zero r₀)
    (Time.exact_cut (t:=Local.time c) front.zero front.one r₁) (v (some k)) (v none)

#print axioms originalCartanColumn22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
