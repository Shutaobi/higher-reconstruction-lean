import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTableHZeroSame31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaOnZero31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! A concrete reference presentation, not the arbitrary previously
selected S: the original actual full singular Yoneda table and the
canonical coherent projection defined by Θ on literal ordinary stalk maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient StalkBounded
open BoundedSingularHom (thetaCycle)
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : Coh R}
local notation "T" => actualSYTable31 k (R:=R)
local notation "Kₚ" => nativePerfectK31 R

def actualSYCoherentCycle31 (f : A.M →ₗ[R] B.M) : (T).ZMap (object A) (object B) 0 :=
  thetaCycle k (StalkComplex.morphism (M:=A) (N:=B) f)

theorem actualSYCoherentCycle_val31 (f : A.M →ₗ[R] B.M) :
    (actualSYCoherentCycle31 k f).val =
      actualSYThetaOnZero31 k Kₚ (object A) (object B) 0 (ULift.up (ordinary f).val) :=
  (actualSYThetaOnZero_apply31 k Kₚ (object A) (object B) 0 (ordinary f).val).symm

private theorem ordinary_zero_map31 :
    (ordinary (0 : A.M →ₗ[R] B.M)).val = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object B).cochain.X (target i 0)) :=
      StalkComplex.nonzero_degree_trivial B i hi
    exact Subsingleton.elim _ _

private theorem ordinary_add_map31 (f g : A.M →ₗ[R] B.M) :
    (ordinary (f+g)).val = (ordinary f).val + (ordinary g).val := by
  funext i
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object B).cochain.X (target i 0)) :=
      StalkComplex.nonzero_degree_trivial B i hi
    exact Subsingleton.elim _ _

private theorem ordinary_scalar_map31 (a : k) (f : A.M →ₗ[R] B.M) :
    (ordinary ((algebraMap k R a) • f)).val = (algebraMap k R a) • (ordinary f).val := by
  funext i
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object B).cochain.X (target i 0)) :=
      StalkComplex.nonzero_degree_trivial B i hi
    exact Subsingleton.elim _ _

theorem actualSYCoherentCycle_zero31 : actualSYCoherentCycle31 k (0 : A.M →ₗ[R] B.M) = 0 := by
  apply Subtype.ext
  rw [actualSYCoherentCycle_val31, ordinary_zero_map31]
  exact map_zero _

theorem actualSYCoherentCycle_add31 (f g : A.M →ₗ[R] B.M) :
    actualSYCoherentCycle31 k (f+g) = actualSYCoherentCycle31 k f + actualSYCoherentCycle31 k g := by
  apply Subtype.ext
  change (actualSYCoherentCycle31 k (f+g)).val =
    (actualSYCoherentCycle31 k f).val + (actualSYCoherentCycle31 k g).val
  rw [actualSYCoherentCycle_val31, actualSYCoherentCycle_val31, actualSYCoherentCycle_val31,
    ordinary_add_map31]
  exact map_add _ (ULift.up (ordinary f).val) (ULift.up (ordinary g).val)

theorem actualSYCoherentCycle_scalar31 (a : k) (f : A.M →ₗ[R] B.M) :
    actualSYCoherentCycle31 k ((algebraMap k R a) • f) = a • actualSYCoherentCycle31 k f := by
  apply Subtype.ext
  change (actualSYCoherentCycle31 k ((algebraMap k R a) • f)).val =
    a • (actualSYCoherentCycle31 k f).val
  rw [actualSYCoherentCycle_val31, actualSYCoherentCycle_val31, ordinary_scalar_map31]
  exact (actualSYThetaOnZero31 k Kₚ (object A) (object B) 0).map_smul a
    (show (block k Kₚ (object A) 0 (object B) 0 : Type (u+1)) from ULift.up (ordinary f).val)

def actualSYCoherentProjectionFunctor31 :
    OriginalCohCat31 R ⥤ Table.OriginalHZeroObj31 T :=
  OriginalCohCat31.stalkFunctor31 R ⋙ (nativeThetaHZeroFunctor31 k ⋙ actualSYHZeroToTable31 k)

def actualSYReferenceModel31 : PointRecovery.Morita.Category.{u,u,u+1} k :=
  ⟨BoundedCoh R, T⟩

def actualSYCoherentProjection31 : Projection R (actualSYReferenceModel31 k (R:=R)) where
  atModule A := object A
  fromMap {A B} := {
    toFun := fun f => Table.degreeZero (actualSYCoherentCycle31 k f)
    map_zero' := by
      change cls ((T).hom (object A) (object B)) 0 (actualSYCoherentCycle31 k 0) = 0
      rw [actualSYCoherentCycle_zero31, map_zero]
    map_add' := by
      intro f g
      change cls ((T).hom (object A) (object B)) 0 (actualSYCoherentCycle31 k (f+g)) =
        cls ((T).hom (object A) (object B)) 0 (actualSYCoherentCycle31 k f) +
          cls ((T).hom (object A) (object B)) 0 (actualSYCoherentCycle31 k g)
      rw [actualSYCoherentCycle_add31, map_add] }
  scalar := by
    intro A B a f
    change cls ((T).hom (object A) (object B)) 0 (actualSYCoherentCycle31 k ((algebraMap k R a) • f)) =
      a • cls ((T).hom (object A) (object B)) 0 (actualSYCoherentCycle31 k f)
    rw [actualSYCoherentCycle_scalar31, map_smul]
  one A := (actualSYCoherentProjectionFunctor31 k (R:=R)).map_id (⟨A⟩ : OriginalCohCat31 R)
  mul := by
    intro A B C f g
    let ff : (⟨A⟩ : OriginalCohCat31 R) ⟶ ⟨B⟩ := f
    let gg : (⟨B⟩ : OriginalCohCat31 R) ⟶ ⟨C⟩ := g
    exact (actualSYCoherentProjectionFunctor31 k (R:=R)).map_comp ff gg

def actualSYReferenceSingularity31 : Singularity k R :=
  ⟨actualSYReferenceModel31 k, actualSYCoherentProjection31 k⟩

theorem actualSYReferenceSingularity_fromMap31 (f : A.M →ₗ[R] B.M) :
    (actualSYReferenceSingularity31 k (R:=R)).coh.fromMap (M:=A) (N:=B) f =
      boundedThetaHZero31 k (StalkComplex.morphism (M:=A) (N:=B) f) := rfl

#print axioms actualSYCoherentCycle_val31
#print axioms actualSYCoherentCycle_zero31
#print axioms actualSYCoherentCycle_add31
#print axioms actualSYCoherentCycle_scalar31
#print axioms actualSYCoherentProjection31
#print axioms actualSYReferenceSingularity31
#print axioms actualSYReferenceSingularity_fromMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
