import HigherReconstruction.D5GeoCompletedChartFamilies

/-! The exact pre-t-cut comparison on the actual module (not just its End
algebra). The original section and its same disk restriction survive
both chosen scalar changes, by the existing generator-preserving term. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule
variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {A V : Type u}
    [AddCommGroup A] [Module (Cartan K) A] [Module (Ambient K) A] [IsScalarTower (Cartan K) (Ambient K) A]
    [AddCommGroup V] [Module (Cartan K) V] [Module (Ambient K) V] [IsScalarTower (Cartan K) (Ambient K) V]
    (hA : OnFamily (K:=K) A) (hV : OnFamily (K:=K) V)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "U" => Ambient K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c

def nativeFamilyCompleteModuleRead (h : OnFamily (K:=K) A) :
    letI := diskModule c mark h
    R ⊗[D] (O ⊗[B] A) ≃ₗ[R] R ⊗[U] A := by
  letI := diskModule c mark h
  letI := diskTower c mark h
  exact compareComplete c mark (diskCoordinates c mark h)

theorem nativeFamilyCompleteModuleRead_original (a : A) :
    letI := diskModule c mark hA
    nativeFamilyCompleteModuleRead c mark hA ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] a)) =
      (1 : R) ⊗ₜ[U] a := by
  letI := diskModule c mark hA
  letI := diskTower c mark hA
  exact term_original (completedSquare c mark)
    (on_original c mark (diskCoordinates c mark hA)) a

theorem nativeFamilyCompleteModuleRead_natural (f : A →ₗ[U] V) :
    letI := diskModule c mark hA
    letI := diskModule c mark hV
    ∀ x : R ⊗[D] (O ⊗[B] A),
      nativeFamilyCompleteModuleRead c mark hV ((familyRestriction c mark hA hV f).baseChange R x) =
        f.baseChange R (nativeFamilyCompleteModuleRead c mark hA x) := by
  letI := diskModule c mark hA
  letI := diskTower c mark hA
  letI := diskModule c mark hV
  letI := diskTower c mark hV
  intro x
  exact term_natural (completedSquare c mark)
    (on_original c mark (diskCoordinates c mark hA))
    (on_original c mark (diskCoordinates c mark hV))
    f (familyRestriction c mark hA hV f) (fun _ => rfl) x

#print axioms nativeFamilyCompleteModuleRead
#print axioms nativeFamilyCompleteModuleRead_original
#print axioms nativeFamilyCompleteModuleRead_natural

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
