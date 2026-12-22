import HigherReconstruction.DiagonalBRTVNativeKoszulFoldParity31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFinite31
import HigherReconstruction.DiagonalBRTVFiniteMF

/-! The two true parity images of Fold form an object of the existing
finite-projective matrix factorization presentation. The strict
arrows obtained by original K-restriction commute with these operators. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev foldParityRange31 (p : ℤ) := LinearMap.range (foldParityProject31 A p)

def foldParityRangeProject31 (p : ℤ) : foldTotalCarrier31 A →ₗ[P k I] foldParityRange31 A p :=
  (foldParityProject31 A p).codRestrict _ fun z => ⟨z,rfl⟩

theorem foldParityRange_retract31 (p : ℤ) :
    (foldParityRangeProject31 A p).comp (foldParityRange31 A p).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change foldParityProject31 A p x.val = x.val
  obtain ⟨z,hz⟩ := x.property
  exact ((congrArg (foldParityProject31 A p) hz).symm.trans
    (LinearMap.congr_fun (foldParityProject_square31 A p) z)).trans hz

theorem foldParityRange_finite31 (p : ℤ) : Module.Finite (P k I) (foldParityRange31 A p) := by
  letI := foldTotal_finite31 A
  apply Module.Finite.of_surjective (foldParityRangeProject31 A p)
  intro x
  obtain ⟨z,hz⟩ := x.property
  exact ⟨z,Subtype.ext hz⟩

theorem foldParityRange_projective31 (p : ℤ)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    Module.Projective (P k I) (foldParityRange31 A p) := by
  letI := foldTotal_projective31 A hA
  exact Module.Projective.of_split (foldParityRange31 A p).subtype
    (foldParityRangeProject31 A p) (foldParityRange_retract31 A p)

def foldParityRangeD31 (p q : ℤ) (h : q%2=(p+1)%2) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 A q :=
  ((foldTotalCurved31 A).domRestrict _).codRestrict _ (by
    intro x
    obtain ⟨z,hz⟩ := x.property
    refine ⟨foldTotalCurved31 A z,?_⟩
    exact (LinearMap.congr_fun (foldParityProject_curved31 A p q h) z).trans
      (congrArg (foldTotalCurved31 A) hz))

def foldTotalFiniteMF31 (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) : Z2.FiniteMF (P k I) F where
  E := foldParityRange31 A 0
  O := foldParityRange31 A 1
  finE := foldParityRange_finite31 A 0
  finO := foldParityRange_finite31 A 1
  projE := foldParityRange_projective31 A 0 hA
  projO := foldParityRange_projective31 A 1 hA
  d₀ := foldParityRangeD31 A 0 1 (by decide)
  d₁ := foldParityRangeD31 A 1 0 (by decide)
  even := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotal_curvature31 A) x.val)
  odd := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotal_curvature31 A) x.val)

variable {A B : KoszulBounded31 F}

def foldParityRangeMap31 (f : A ⟶ B) (p : ℤ) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 B p :=
  ((foldTotalMap31 f).domRestrict _).codRestrict _ (by
    intro x
    obtain ⟨z,hz⟩ := x.property
    refine ⟨foldTotalMap31 f z,?_⟩
    exact (LinearMap.congr_fun (foldParityProject_map31 f p) z).trans (congrArg (foldTotalMap31 f) hz))

theorem foldParityRangeMap_d31 (f : A ⟶ B) (p q : ℤ) (h : q%2=(p+1)%2) :
    (foldParityRangeMap31 f q).comp (foldParityRangeD31 A p q h) =
      (foldParityRangeD31 B p q h).comp (foldParityRangeMap31 f p) :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalMap_curved31 f) x.val)

#print axioms foldParityRange_retract31
#print axioms foldParityRange_finite31
#print axioms foldParityRange_projective31
#print axioms foldTotalFiniteMF31
#print axioms foldParityRangeMap_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
