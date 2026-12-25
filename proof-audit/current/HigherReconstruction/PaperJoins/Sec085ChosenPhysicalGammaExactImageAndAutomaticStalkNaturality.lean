import HigherReconstruction.PaperJoins.Sec085ChosenPhysicalGammaFiniteArrowsByNativeInverse
import HigherReconstruction.PaperJoins.Sec085SameActualGammaAndCanonicalCokerArrowComposition

/- Choose the OLD finite-module projection and the marked realization
jointly, as the actual fully faithful preimage of the published native
stalk functor. This is not a statement about an arbitrary pre-existing
ExactImage. The true short-exact-sequence/cone property of this one
triangulated quotient remains explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory PointRecovery.Morita
open HigherReconstruction.Periodic HigherReconstruction.FiniteQuotient
open SYStalk.OmegaCup31
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1900000
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (Y : Cat.World.{0,1} k)
variable (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
variable (inc : Table.Embedding (k:=k) Y.enhancement.dg (actualSYReferenceSingularity31 k (R:=R)).model.dg)
variable (lift : ∀ N : BRTV.Coh R, Table.Match (actualSYReferenceSingularity31 k (R:=R)).model.dg
    (inc.obj (@Γ N.M N.group N.mod N.finite)) ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule N))

def actualChosenStalkGradedMap85 (N T : Coh R) :
    (N.M →ₗ[R] T.M) →+ Y.G.Hom (Γ N.M) (Γ T.M) :=
  ((Y.G.space k (Γ N.M) (Γ T.M) 0).subtype.toAddMonoidHom).comp
    ((Y.B.zeroClass (Γ N.M) (Γ T.M)).toLinearMap.toAddMonoidHom.comp
      (actualChosenStalkHZeroMap85 Y Γ inc lift N T))

/-- This only says that short exact sequences under the actual
ordinary finite-module projection are triangles. No second functor
or compatibility with any MF endomorphism is assumed. -/
def ActualChosenStalkShortExactTriangles85 : Prop :=
  ∀ (N T U : Coh R) (i : N.M →ₗ[R] T.M) (p : T.M →ₗ[R] U.M),
    Function.Injective i → Function.Surjective p → (∀ y, p y = 0 ↔ ∃ x, i x = y) →
      ∃ δ : Y.G.Hom (Γ U.M) (Γ N.M),
        Y.G.Triangle (actualChosenStalkGradedMap85 Y Γ inc lift N T i)
          (actualChosenStalkGradedMap85 Y Γ inc lift T U p) δ

variable (exactTriangles : ActualChosenStalkShortExactTriangles85 Y Γ inc lift)
private def bundleFiniteForGamma85 (R : Type) [CommRing R] (N : Type)
    [AddCommGroup N] [Module R N] [Module.Finite R N] : Coh R := { M := N }

include exactTriangles in
def actualChosenOldWorldExactImage85 : ExactImage R Y.G Γ where
  map := by
    intro N T _ _ _ _ _ _
    exact actualChosenStalkGradedMap85 Y Γ inc lift
      (bundleFiniteForGamma85 R N) (bundleFiniteForGamma85 R T)
  grade := by
    intro N T _ _ _ _ _ _ f
    exact (Y.B.zeroClass _ _ (actualChosenStalkHZeroMap85 Y Γ inc lift
      (bundleFiniteForGamma85 R N) (bundleFiniteForGamma85 R T) f)).property
  identity := by
    intro N _ _ _
    let B := bundleFiniteForGamma85 R N
    change (Y.B.zeroClass (Γ N) (Γ N)
        (actualChosenStalkHZeroMap85 Y Γ inc lift B B LinearMap.id)).val = Y.G.one (Γ N)
    rw [actualChosenStalkHZeroMap_id85]
    exact Y.B.unitClass (Γ N)
  comp := by
    intro N T U _ _ _ _ _ _ _ _ _ f g
    let X := bundleFiniteForGamma85 R N
    let Z := bundleFiniteForGamma85 R T
    let V := bundleFiniteForGamma85 R U
    exact (Y.B.composeClass (actualChosenStalkHZeroMap85 Y Γ inc lift Z V g)
      (actualChosenStalkHZeroMap85 Y Γ inc lift X Z f)).symm.trans
      (congrArg (fun t => (Y.B.zeroClass (Γ N) (Γ U) t).val)
        (actualChosenStalkHZeroMap_comp85 Y Γ inc lift X Z V f g).symm)
  seq := by
    intro N T U _ _ _ _ _ _ _ _ _ i p hi hp hker
    exact exactTriangles (bundleFiniteForGamma85 R N) (bundleFiniteForGamma85 R T)
      (bundleFiniteForGamma85 R U) i p hi hp hker

private theorem actualChosenOldWorldGradedRead85 (N T : Coh R) (f : N.M →ₗ[R] T.M) :
    (actualChosenOldWorldExactImage85 Y Γ inc lift exactTriangles).map f =
      (Y.B.zeroClass (Γ N.M) (Γ T.M) (actualChosenStalkHZeroMap85 Y Γ inc lift N T f)).val := by
  cases N
  cases T
  rfl

private theorem actualChosenOldWorldZeroRead85 (N T : Coh R) (f : N.M →ₗ[R] T.M) :
    actualFiniteZeroClass85 Y Γ (actualChosenOldWorldExactImage85 Y Γ inc lift exactTriangles)
      (N:=N) (T:=T) f = actualChosenStalkHZeroMap85 Y Γ inc lift N T f := by
  let E := Y.B.zeroClass (Γ N.M) (Γ T.M)
  let image := actualChosenOldWorldExactImage85 Y Γ inc lift exactTriangles
  let u : Y.G.space k (Γ N.M) (Γ T.M) 0 := ⟨image.map f, image.grade f⟩
  let v := actualChosenStalkHZeroMap85 Y Γ inc lift N T f
  have hu : u = E v := Subtype.ext (actualChosenOldWorldGradedRead85 Y Γ inc lift exactTriangles N T f)
  exact (congrArg (fun z => E.symm z) hu).trans (E.symm_apply_apply v)

/-- The selected old/new finite-module map square now follows from
the construction for *all* linear maps simultaneously, not from a
choice of compatible squares one arrow at a time. -/
def actualGammaSelectionFromCanonicalExactImage85 :
    ActualGammaStalkNaturalSelection85 Y Γ
      (actualChosenOldWorldExactImage85 Y Γ inc lift exactTriangles) inc where
  app N := chosenActualLiftIso85 Y Γ inc lift N
  map N T f := by
    rw [actualChosenOldWorldZeroRead85, actualChosenStalkHZeroMap_read85]
    simp [Category.assoc]

#print axioms actualChosenOldWorldExactImage85
#print axioms actualGammaSelectionFromCanonicalExactImage85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end