import HigherReconstruction.DiagonalBRTVActualGammaProjectionAdd31

/-! The actual Γ and S maps agree on integer multiples of a unit
under every endpoint isomorphism. For a k-scalar the chosen endpoint
is irrelevant too, but the required k-scalar law of Γ is explicit:
additivity alone is not replaced by k-linearity. -/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (exacts onH)
universe u v w
variable {k : Type u} [Field k] {A : Type w} {L : Table.{u,v,w} k A}
variable {X Y : A}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

theorem original_hzero_post_scalarUnit31 (e : L.Hom X Y 0) (c : k) :
    L.comp (zero_add (0:ℤ)) e (c • L.ident X) = c • e := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom X Y) 0).mkQ_surjective e
  change L.comp (zero_add (0:ℤ)) (degreeZero z) (c • L.ident X) = c • degreeZero z
  calc
    _ = onH (post X z) 0 (c • L.ident X) := (postH z _).symm
    _ = c • onH (post X z) 0 (L.ident X) := map_smul (onH (post X z) 0) _ _
    _ = _ := by rw [postH,(unitH (degreeZero z)).2]

theorem original_hzero_pre_scalarUnit31 (e : L.Hom X Y 0) (c : k) :
    L.comp (zero_add (0:ℤ)) (c • L.ident Y) e = c • e := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom X Y) 0).mkQ_surjective e
  change L.comp (add_zero (0:ℤ)) (c • L.ident Y) (degreeZero z) = c • degreeZero z
  calc
    _ = onH (pre Y z) 0 (c • L.ident Y) := (preH z _).symm
    _ = c • onH (pre Y z) 0 (L.ident Y) := map_smul (onH (pre Y z) 0) _ _
    _ = _ := by rw [preH,(unitH (degreeZero z)).1]

theorem original_hzero_scalarUnit_natural31 (e : L.Hom X Y 0) (c : k) :
    L.comp (zero_add (0:ℤ)) e (c • L.ident X) =
      L.comp (zero_add (0:ℤ)) (c • L.ident Y) e :=
  (original_hzero_post_scalarUnit31 e c).trans (original_hzero_pre_scalarUnit31 e c).symm

#print axioms original_hzero_scalarUnit_natural31
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "𝒢" => p.originalGammaInSing31 J
local notation "𝒬" => p.originalSProjection31

abbrev originalGammaScalarMap31 (M : OriginalCohCat31 R) (a : k) : M ⟶ M :=
  (algebraMap k R a) • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)

abbrev originalGammaIntMap31 (M : OriginalCohCat31 R) (n : ℤ) : M ⟶ M :=
  n • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)

/-- This square is genuine and unconditional for any choice of endpoint
iso, using only the verified additive operations of the actual maps. -/
theorem originalGammaProjection_intSquare31 (M : OriginalCohCat31 R)
    (η : 𝒢.obj M ≅ 𝒬.obj M) (n : ℤ) :
    𝒢.map (originalGammaIntMap31 M n) ≫ η.hom =
      η.hom ≫ 𝒬.map (originalGammaIntMap31 M n) := by
  let d : M.coh.M →ₗ[R] M.coh.M := LinearMap.id
  have hg : 𝒢.map (originalGammaIntMap31 M n) =
      n • (𝟙 (𝒢.obj M) : 𝒢.obj M ⟶ 𝒢.obj M) := by
    change p.originalGammaInSingAdd31 J M M (n • d) = _
    rw [map_zsmul, p.originalGammaInSingAdd31_read J]
    exact congrArg (fun v => n • v) (𝒢.map_id M)
  have hs : 𝒬.map (originalGammaIntMap31 M n) =
      n • (𝟙 (𝒬.obj M) : 𝒬.obj M ⟶ 𝒬.obj M) := by
    change p.singular.coh.fromMap (M:=M.coh) (N:=M.coh) (n • d) = _
    rw [map_zsmul,p.singular.coh.one]
  rw [hg,hs]
  simpa only [Int.cast_smul_eq_zsmul k] using
    (Table.original_hzero_scalarUnit_natural31 (L:=p.singular.model.dg) η.hom (n : k))

/-- The remaining scalar equation is not a choice of a better η. It
is equivalent to Γ itself acting k-linearly on this scalar identity. -/
theorem originalGammaProjection_scalarSquare_iff31 (M : OriginalCohCat31 R)
    (η : 𝒢.obj M ≅ 𝒬.obj M) (a : k) :
    (𝒢.map (originalGammaScalarMap31 M a) ≫ η.hom =
      η.hom ≫ 𝒬.map (originalGammaScalarMap31 M a)) ↔
    𝒢.map (originalGammaScalarMap31 M a) =
      a • (𝟙 (𝒢.obj M) : 𝒢.obj M ⟶ 𝒢.obj M) := by
  have hs : 𝒬.map (originalGammaScalarMap31 M a) =
      a • (𝟙 (𝒬.obj M) : 𝒬.obj M ⟶ 𝒬.obj M) := by
    change p.singular.coh.fromMap (M:=M.coh) (N:=M.coh)
      ((algebraMap k R a) • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)) = _
    rw [p.singular.coh.scalar,p.singular.coh.one]
  rw [hs]
  have h :
      (a • (𝟙 (𝒢.obj M) : 𝒢.obj M ⟶ 𝒢.obj M)) ≫ η.hom =
        η.hom ≫ (a • (𝟙 (𝒬.obj M) : 𝒬.obj M ⟶ 𝒬.obj M)) :=
    Table.original_hzero_scalarUnit_natural31 (L:=p.singular.model.dg) η.hom a
  constructor
  · intro hf
    exact (cancel_mono η.hom).mp (hf.trans h.symm)
  · intro hf
    rw [hf]
    exact h

#print axioms originalGammaProjection_intSquare31
#print axioms originalGammaProjection_scalarSquare_iff31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
