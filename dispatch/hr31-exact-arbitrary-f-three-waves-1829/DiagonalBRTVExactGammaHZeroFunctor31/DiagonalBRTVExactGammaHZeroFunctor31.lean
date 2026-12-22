import HigherReconstruction.PeifferExactImage
import HigherReconstruction.DiagonalPeriodMatch
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Ordinary coherent maps as the actual degree-zero dg classes of
the original exact Gamma. This does not choose a new functor in the
old S or interpret an object-only p.module match as a natural one. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Periodic (Cat)
universe u
variable {k R : Type u} [Field k] [CommRing R]
variable {Y : Cat.World.{u,u+1} k}
variable {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
variable (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalGammaHZeroObj31 (M : OriginalCohCat31 R) :
    Table.OriginalHZeroObj31 Y.enhancement.dg := ⟨Γ M.coh.M⟩

def originalGammaHZeroClass31 {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    originalGammaHZeroObj31 (Γ:=Γ) M ⟶ originalGammaHZeroObj31 (Γ:=Γ) N :=
  (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)).symm
    ⟨J.map (X:=M.coh.M) (Y:=N.coh.M) f,J.grade f⟩

theorem originalGammaHZeroClass31_read {M N : OriginalCohCat31 R} (f : M ⟶ N) :
    (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M) (J.originalGammaHZeroClass31 f)).val =
      J.map (X:=M.coh.M) (Y:=N.coh.M) f := by
  simp only [originalGammaHZeroClass31,LinearEquiv.apply_symm_apply]

theorem originalGammaHZeroClass31_id (M : OriginalCohCat31 R) :
    J.originalGammaHZeroClass31 (𝟙 M) = 𝟙 (originalGammaHZeroObj31 (Γ:=Γ) M) := by
  apply (Y.B.zeroClass (Γ M.coh.M) (Γ M.coh.M)).injective
  apply Subtype.ext
  change (Y.B.zeroClass (Γ M.coh.M) (Γ M.coh.M) (J.originalGammaHZeroClass31 (𝟙 M))).val =
    (Y.B.zeroClass (Γ M.coh.M) (Γ M.coh.M) (Y.enhancement.dg.ident (Γ M.coh.M))).val
  rw [originalGammaHZeroClass31_read,Y.B.unitClass]
  exact J.identity M.coh.M

theorem originalGammaHZeroClass31_comp {M N T : OriginalCohCat31 R} (f : M ⟶ N) (g : N ⟶ T) :
    J.originalGammaHZeroClass31 (f ≫ g) = J.originalGammaHZeroClass31 f ≫ J.originalGammaHZeroClass31 g := by
  apply (Y.B.zeroClass (Γ M.coh.M) (Γ T.coh.M)).injective
  apply Subtype.ext
  change (Y.B.zeroClass (Γ M.coh.M) (Γ T.coh.M) (J.originalGammaHZeroClass31 (f ≫ g))).val =
    (Y.B.zeroClass (Γ M.coh.M) (Γ T.coh.M)
      (Y.enhancement.dg.comp (zero_add (0:ℤ)) (J.originalGammaHZeroClass31 g) (J.originalGammaHZeroClass31 f))).val
  rw [originalGammaHZeroClass31_read,Y.B.composeClass,originalGammaHZeroClass31_read,originalGammaHZeroClass31_read]
  exact (J.comp f g).symm

def originalGammaHZeroFunctor31 : OriginalCohCat31 R ⥤ Table.OriginalHZeroObj31 Y.enhancement.dg where
  obj := originalGammaHZeroObj31 (Γ:=Γ)
  map f := J.originalGammaHZeroClass31 f
  map_id := J.originalGammaHZeroClass31_id
  map_comp f g := J.originalGammaHZeroClass31_comp f g

#print axioms originalGammaHZeroClass31_read
#print axioms originalGammaHZeroClass31_id
#print axioms originalGammaHZeroClass31_comp
#print axioms originalGammaHZeroFunctor31
end HigherReconstruction.FiniteQuotient.ExactImage
end
