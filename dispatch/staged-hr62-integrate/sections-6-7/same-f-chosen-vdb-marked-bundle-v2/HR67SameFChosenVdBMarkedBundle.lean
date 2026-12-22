import D5ActualRelativeSectionUnitMarkedSummand
import D5ActualStructureModuleUnitNormalization
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! The literal sheaf bundle underlying the chosen minus-one Van den
Bergh generator. For the P₁ of (3.10), take the actual binary biproduct
O_Y ⊞ P₁ in Y.Modules. There is no independent T, choice of its free mark,
or choice of its complementary sheaf. This constructs the original mark
only; formation of the (3.10) extension, projective generation, and
the natural End evaluation theorem are the stated geometric inputs. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

variable {Y : Scheme.{u}} (P₁ : Y.Modules)

def nativeSameFChosenVdBBundle : Y.Modules :=
  nativeStructureModule Y ⊞ P₁

def nativeSameFChosenVdBFreeIncl : nativeStructureModule Y ⟶ nativeSameFChosenVdBBundle P₁ :=
  biprod.inl

def nativeSameFChosenVdBFreeProj : nativeSameFChosenVdBBundle P₁ ⟶ nativeStructureModule Y :=
  biprod.fst

theorem nativeSameFChosenVdBFreeSplit :
    nativeSameFChosenVdBFreeIncl P₁ ≫ nativeSameFChosenVdBFreeProj P₁ = 𝟙 (nativeStructureModule Y) :=
  biprod.inl_fst

def nativeSameFChosenVdBMarkedComplement :
    NativeActualMarkedModuleSummand (nativeSameFChosenVdBBundle P₁)
      (1 - End.of (nativeSameFChosenVdBFreeProj P₁ ≫ nativeSameFChosenVdBFreeIncl P₁)) := by
  let O := nativeStructureModule Y
  let T := nativeSameFChosenVdBBundle P₁
  let j₁ : P₁ ⟶ T := biprod.inr
  let p₁ : T ⟶ P₁ := biprod.snd
  let e₀ : End T := End.of (nativeSameFChosenVdBFreeProj P₁ ≫ nativeSameFChosenVdBFreeIncl P₁)
  let e₁ : End T := End.of (p₁ ≫ j₁)
  refine { summand := P₁, incl := j₁, proj := p₁, split := biprod.inr_snd, mark := ?_ }
  have h : e₀ + e₁ = (1 : End T) := by
    change (biprod.fst : O ⊞ P₁ ⟶ O) ≫ biprod.inl +
      (biprod.snd : O ⊞ P₁ ⟶ P₁) ≫ biprod.inr = 𝟙 (O ⊞ P₁)
    exact biprod.total
  change e₁ = 1 - e₀
  calc
    e₁ = e₁ + e₀ - e₀ := (add_sub_cancel_right e₁ e₀).symm
    _ = 1 - e₀ := congrArg (fun z : End T => z - e₀) ((add_comm e₁ e₀).trans h)

#print axioms nativeSameFChosenVdBFreeSplit
#print axioms nativeSameFChosenVdBMarkedComplement
end HigherReconstruction.D5ActualAffine
end
