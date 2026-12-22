import HigherReconstruction.DiagonalBRTVActualGammaProjectionCoherence31

/-! Reconstruct the unique raw Γ-arrow expected from the *existing*
S projection of f and these very object matches. This is only a
readback: it is never substituted for the original J.map f. The
equality of the two is precisely the missing naturality. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [Fintype I] {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "𝒢" => originalGammaInSing31 p J
local notation "𝒬" => originalSProjection31 p

def canonicalGammaSRead31 {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    (𝒢).obj M ⟶ (𝒢).obj N :=
  (eM.hom ≫ (𝒬).map f) ≫ eN.inv

theorem canonicalGammaSRead31_post {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    p.canonicalGammaSRead31 J eM eN f ≫ eN.hom = eM.hom ≫ (𝒬).map f := by
  simp only [canonicalGammaSRead31,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem canonicalGammaSRead31_iff_square {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    (𝒢).map f = p.canonicalGammaSRead31 J eM eN f ↔
      (𝒢).map f ≫ eN.hom = eM.hom ≫ (𝒬).map f := by
  have h := p.canonicalGammaSRead31_post J eM eN f
  constructor
  · intro u
    exact (congrArg (fun v : (𝒢).obj M ⟶ (𝒢).obj N => v ≫ eN.hom) u).trans h
  · intro u
    exact (cancel_mono eN.hom).mp (u.trans h.symm)

def canonicalGammaRawRead31 {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    Y.G.Hom (Γ M.coh.M) (Γ N.coh.M) :=
  (Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)
    ((p.includeΓ.mapH (Γ M.coh.M) (Γ N.coh.M)).symm (p.canonicalGammaSRead31 J eM eN f))).val

theorem canonicalGammaRawRead31_iff_square {M N : OriginalCohCat31 R}
    (eM : (𝒢).obj M ≅ (𝒬).obj M) (eN : (𝒢).obj N ≅ (𝒬).obj N) (f : M ⟶ N) :
    J.map (X:=M.coh.M) (Y:=N.coh.M) f = p.canonicalGammaRawRead31 J eM eN f ↔
      (𝒢).map f ≫ eN.hom = eM.hom ≫ (𝒬).map f := by
  let L := Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)
  let W := p.includeΓ.mapH (Γ M.coh.M) (Γ N.coh.M)
  let x := J.originalGammaHZeroClass31 (M:=M) (N:=N) f
  let y := p.canonicalGammaSRead31 J eM eN f
  have h₁ : J.map (X:=M.coh.M) (Y:=N.coh.M) f =
      p.canonicalGammaRawRead31 J eM eN f ↔ x = W.symm y := by
    rw [← J.originalGammaHZeroClass31_read (M:=M) (N:=N) f]
    change (L x).val = (L (W.symm y)).val ↔ _
    exact ⟨fun h => L.injective (Subtype.ext h),congrArg (fun z => (L z).val)⟩
  have h₂ : x = W.symm y ↔ (𝒢).map f = y := by
    change x = W.symm y ↔ W x = y
    rw [← W.apply_symm_apply y]
    exact W.injective.eq_iff.symm
  exact h₁.trans (h₂.trans (p.canonicalGammaSRead31_iff_square J eM eN f))

#print axioms canonicalGammaSRead31
#print axioms canonicalGammaSRead31_iff_square
#print axioms canonicalGammaRawRead31_iff_square
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
