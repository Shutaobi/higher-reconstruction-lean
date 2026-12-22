import HigherReconstruction.DiagonalBRTVSelectedCommonCohLocalization31

/-!
The common localization at the literal selected augmentation transports
the actual R-scalar endomorphisms of the selected cokernel to those of the
same residue module. The maximal ideal is killed already in this common
ordinary category. Its zero here is explicitly the image of the zero
ordinary map; no additive structure on a generic localization is assumed.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian MvPowerSeries
universe u v
variable {R : Type u} [CommRing R]

def originalCohScalar31 (M : Coh R) (r : R) :
    (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨M⟩ :=
  r • (LinearMap.id : M.M →ₗ[R] M.M)

/-- The literal zero ordinary linear map, not zero in an ordinary localization. -/
def originalCohZero31 (M : Coh R) :
    (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨M⟩ :=
  (0 : M.M →ₗ[R] M.M)

theorem originalCohScalar_natural31 {M N : Coh R} (r : R)
    (f : (⟨M⟩ : OriginalCohCat31 R) ⟶ ⟨N⟩) :
    originalCohScalar31 M r ≫ f = f ≫ originalCohScalar31 N r := by
  let f₀ : M.M →ₗ[R] N.M := f
  apply LinearMap.ext
  intro z
  change f₀ (r • z) = r • f₀ z
  exact map_smul f₀ r z

theorem originalCohScalar_residue_mem31 [IsLocalRing R] (r : R)
    (hr : r ∈ IsLocalRing.maximalIdeal R) :
    originalCohScalar31 (Coh.residue R) r = originalCohZero31 (Coh.residue R) := by
  apply LinearMap.ext
  intro z
  change r • (z : R ⧸ IsLocalRing.maximalIdeal R) = 0
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (r*a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (IsLocalRing.maximalIdeal R).mul_mem_right a hr

private theorem oneExactEnd_conj_of_commute31 {C : Type v} [Category.{u} C]
    {A B : C} (α : A ⟶ B) (f : A ⟶ A) (g : B ⟶ B) (h : f ≫ α = α ≫ g) :
    (oneExactQ31 α).map f =
      (oneExactIso31 α).hom ≫ (oneExactQ31 α).map g ≫ (oneExactIso31 α).inv := by
  let Q := oneExactQ31 α
  let i := oneExactIso31 α
  have hmap : Q.map f ≫ i.hom = i.hom ≫ Q.map g := by
    change Q.map f ≫ Q.map α = Q.map α ≫ Q.map g
    rw [← Q.map_comp, ← Q.map_comp, h]
  calc
    _ = (Q.map f ≫ i.hom) ≫ i.inv := by
      rw [Category.assoc, i.hom_inv_id, Category.comp_id]
    _ = _ := by rw [hmap, Category.assoc]

variable {k I : Type u} [Field k] [Fintype I] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
open PointRecovery (point)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R
local notation "α" => selectedCohAlpha31 s h hb

theorem selectedCohCommon_scalar_conj31 (r : R) :
    (oneExactQ31 α).map (originalCohScalar31 C₀ r) =
      (oneExactIso31 α).hom ≫ (oneExactQ31 α).map (originalCohScalar31 K₀ r) ≫
        (oneExactIso31 α).inv :=
  oneExactEnd_conj_of_commute31 α _ _ (originalCohScalar_natural31 r α)

theorem selectedCohCommon_scalar_mem_max31 (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (oneExactQ31 α).map (originalCohScalar31 C₀ r) =
      (oneExactQ31 α).map (originalCohZero31 C₀) := by
  have h0 : originalCohZero31 C₀ ≫ α = α ≫ originalCohZero31 K₀ := by
    let a : (C₀).M →ₗ[R] (K₀).M := α
    apply LinearMap.ext
    intro z
    change a (0 : (C₀).M) = 0
    exact map_zero a
  have hconj := selectedCohCommon_scalar_conj31 s h hb r
  rw [originalCohScalar_residue_mem31 r hr] at hconj
  exact hconj.trans (oneExactEnd_conj_of_commute31 α _ _ h0).symm

#print axioms originalCohScalar_residue_mem31
#print axioms selectedCohCommon_scalar_conj31
#print axioms selectedCohCommon_scalar_mem_max31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
