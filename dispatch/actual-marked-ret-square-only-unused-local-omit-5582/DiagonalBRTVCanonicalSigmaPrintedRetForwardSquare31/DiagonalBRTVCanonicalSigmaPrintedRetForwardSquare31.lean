import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedRetCoordinateRead31

/-! The small categorical cancellation at explicit object endpoints,
then its one exact specialization to the original printed retraction. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe x y
variable {C : Type x} [CategoryTheory.Category.{y} C] {V W X P K : C}

theorem printedRet_of_coherentCoordinates31
    (c : V ≅ W) (u : X ≅ P) (v : W ≅ K)
    (p : W ⟶ X) (s : V ⟶ P) (r : K ⟶ P)
    (hn : s ≫ u.inv = c.hom ≫ p)
    (hr : r = (v.inv ≫ c.inv) ≫ s) :
    p ≫ u.hom = v.hom ≫ r := by
  calc
    p ≫ u.hom = (c.inv ≫ (c.hom ≫ p)) ≫ u.hom :=
      congrArg (fun f => f ≫ u.hom) (c.inv_hom_id_assoc p).symm
    _ = (c.inv ≫ (s ≫ u.inv)) ≫ u.hom :=
      congrArg (fun g => (c.inv ≫ g) ≫ u.hom) hn.symm
    _ = c.inv ≫ s := by
      simp only [Category.assoc, u.inv_hom_id, Category.comp_id]
    _ = v.hom ≫ ((v.inv ≫ c.inv) ≫ s) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := congrArg (fun g => v.hom ≫ g) hr.symm

#print axioms printedRet_of_coherentCoordinates31
end HigherReconstruction.PointRecovery.Morita
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
variable (nz : A.potential ≠ 0)
local notation "Σ₀" => canonicalSigmaPrintedFunctor31 e nz
local notation "u₀" => canonicalSigmaPrintedPartImageIso31 e nz
local notation "v₀" => canonicalSigmaPrintedPointImageIso31 e nz


theorem canonicalSigmaPrintedRetForwardSquare31 :
    (Σ₀).map (canonicalSigmaPrintedRetClass31 A) ≫ (u₀).hom =
      (v₀).hom ≫ canonicalPrintedResidueToP031 e nz :=
  calc
    _ = (canonicalSigmaPrintedRet31 e nz) ≫ (u₀).hom :=
      congrArg (fun f => f ≫ (u₀).hom) (canonicalSigmaPrintedFunctor_ret31 e nz)
    _ = _ := printedRet_of_coherentCoordinates31
      (canonicalSigmaPrintedWholeCokerImageIso31 e nz) (u₀) (v₀)
      (canonicalSigmaPrintedRet31 e nz) (canonicalSigmaPrintedCoherentRetImage31 e)
      (canonicalPrintedResidueToP031 e nz)
      (canonicalSigmaPrintedRetCoordinateSquare31 e nz) (canonicalPrintedResidueToP0_coordinate31 e nz)

#print axioms canonicalSigmaPrintedRetForwardSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
