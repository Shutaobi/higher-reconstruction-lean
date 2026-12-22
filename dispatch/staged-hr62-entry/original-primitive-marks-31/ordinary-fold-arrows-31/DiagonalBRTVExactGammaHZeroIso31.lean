import HigherReconstruction.DiagonalBRTVExactGammaHZeroFunctor31

/-! The genuine raw zero-degree inverse pulls back along zeroClass.
Its forward H⁰ arrow is the actual Γ image when its given raw entry
is J.map f, not merely some isomorphism with these endpoints. -/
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

def originalGammaHZeroIso31 {M N : OriginalCohCat31 R}
    (e : Y.G.Iso (Γ M.coh.M) (Γ N.coh.M) 0) :
    originalGammaHZeroObj31 (Γ:=Γ) M ≅ originalGammaHZeroObj31 (Γ:=Γ) N := by
  let x := (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)).symm ⟨e.hom,e.grade⟩
  let y := (Y.B.zeroClass (Γ N.coh.M) (Γ M.coh.M)).symm
    ⟨e.inv,by simpa only [neg_zero] using e.cog⟩
  refine ⟨x,y,?_,?_⟩
  · apply (Y.B.zeroClass (Γ M.coh.M) (Γ M.coh.M)).injective
    apply Subtype.ext
    change (Y.B.zeroClass (Γ M.coh.M) (Γ M.coh.M)
      (Y.B.chain.table.comp (zero_add (0:ℤ)) y x)).val =
        (Y.B.zeroClass (Γ M.coh.M) (Γ M.coh.M) (Y.B.chain.table.ident (Γ M.coh.M))).val
    rw [Y.B.composeClass,Y.B.unitClass]
    simpa only [x,y,LinearEquiv.apply_symm_apply] using e.left
  · apply (Y.B.zeroClass (Γ N.coh.M) (Γ N.coh.M)).injective
    apply Subtype.ext
    change (Y.B.zeroClass (Γ N.coh.M) (Γ N.coh.M)
      (Y.B.chain.table.comp (zero_add (0:ℤ)) x y)).val =
        (Y.B.zeroClass (Γ N.coh.M) (Γ N.coh.M) (Y.B.chain.table.ident (Γ N.coh.M))).val
    rw [Y.B.composeClass,Y.B.unitClass]
    simpa only [x,y,LinearEquiv.apply_symm_apply] using e.right

theorem originalGammaHZeroIso31_hom {M N : OriginalCohCat31 R}
    (e : Y.G.Iso (Γ M.coh.M) (Γ N.coh.M) 0) (f : M ⟶ N)
    (h : e.hom = J.map (X:=M.coh.M) (Y:=N.coh.M) f) :
    (originalGammaHZeroIso31 (M:=M) (N:=N) e).hom = J.originalGammaHZeroClass31 f := by
  change (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)).symm ⟨e.hom,e.grade⟩ =
    (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)).symm
      ⟨J.map (X:=M.coh.M) (Y:=N.coh.M) f,J.grade f⟩
  exact congrArg (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)).symm (Subtype.ext h)

theorem originalGammaHZero_isIso_of_raw31 {M N : OriginalCohCat31 R}
    (e : Y.G.Iso (Γ M.coh.M) (Γ N.coh.M) 0) (f : M ⟶ N)
    (h : e.hom = J.map (X:=M.coh.M) (Y:=N.coh.M) f) :
    IsIso (J.originalGammaHZeroFunctor31.map f) := by
  change IsIso (J.originalGammaHZeroClass31 f)
  rw [← J.originalGammaHZeroIso31_hom e f h]
  infer_instance

#print axioms originalGammaHZeroIso31_hom
#print axioms originalGammaHZero_isIso_of_raw31
end HigherReconstruction.FiniteQuotient.ExactImage
end
