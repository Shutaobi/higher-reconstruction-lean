import HigherReconstruction.DiagonalBRTVActualGammaProjectionAdd31
import HigherReconstruction.DiagonalBRTVOriginalProjectiveStalk31

/-! The two actual original projections kill a map factoring through
a stalk with zero H⁰ identity. The existing object match supplies
vanishing of the Γ identity, without any claim that the matches are
natural on arbitrary maps. -/
noncomputable section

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
local notation "L" => p.singular.model.dg

theorem originalGammaStalk_ident_zero31 (P : OriginalCohCat31 R)
    (hz : L.ident (p.singular.coh.atModule P.coh) = 0) :
    L.ident (p.includeΓ.obj (Γ P.coh.M)) = 0 := by
  obtain ⟨e⟩ := p.originalGammaProjection_object31 J P
  have he : e.hom = 0 := L.hzero_to_identZero31 hz e.hom
  have h : (𝟙 (𝒢.obj P) : 𝒢.obj P ⟶ 𝒢.obj P) = 0 := by
    calc
      𝟙 _ = e.hom ≫ e.inv := e.hom_inv_id.symm
      _ = 0 := by
        rw [he]
        exact L.comp_zero_rightH031 e.inv
  exact h

theorem originalGammaProjection_factor_zero31 {M N P : OriginalCohCat31 R}
    (hz : L.ident (p.singular.coh.atModule P.coh) = 0)
    (u : M ⟶ P) (v : P ⟶ N) :
    𝒢.map (u ≫ v) = 0 ∧ 𝒬.map (u ≫ v) = 0 := by
  have hg : 𝒢.map u = 0 :=
    L.hzero_to_identZero31 (p.originalGammaStalk_ident_zero31 J P hz) (𝒢.map u)
  have hs : 𝒬.map u = 0 := L.hzero_to_identZero31 hz (𝒬.map u)
  constructor
  · rw [Functor.map_comp,hg]
    exact L.comp_zero_rightH031 (𝒢.map v)
  · rw [Functor.map_comp,hs]
    exact L.comp_zero_rightH031 (𝒬.map v)

theorem originalGammaProjection_stable_eq31 {M N P : OriginalCohCat31 R}
    (hz : L.ident (p.singular.coh.atModule P.coh) = 0)
    (f g : M.coh.M →ₗ[R] N.coh.M) (u : M ⟶ P) (v : P ⟶ N)
    (he : f-g = (u ≫ v : M ⟶ N)) :
    𝒢.map (X:=M) (Y:=N) f = 𝒢.map (X:=M) (Y:=N) g ∧
      𝒬.map (X:=M) (Y:=N) f = 𝒬.map (X:=M) (Y:=N) g := by
  obtain ⟨hg,hs⟩ := p.originalGammaProjection_factor_zero31 J hz u v
  constructor
  · apply sub_eq_zero.mp
    have h := congrArg (p.originalGammaInSingAdd31 J M N) he
    simpa only [map_sub,p.originalGammaInSingAdd31_read J,hg] using h
  · apply sub_eq_zero.mp
    change p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) f -
      p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) g = 0
    change p.singular.coh.fromMap (M:=M.coh) (N:=N.coh) (u ≫ v : M ⟶ N) = 0 at hs
    have h := congrArg (p.singular.coh.fromMap (M:=M.coh) (N:=N.coh)) he
    simpa only [map_sub,hs] using h

#print axioms originalGammaStalk_ident_zero31
#print axioms originalGammaProjection_factor_zero31
#print axioms originalGammaProjection_stable_eq31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
