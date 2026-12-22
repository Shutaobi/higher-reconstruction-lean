import D5ActualGlobalEndAlgebraScalar
import D5ActualUnitInclusionFromGlobalSection

/-! A basis of actual opens can certify that a genuine global j:O→T
is injective on all opens, and that its image lies in the fixed global
projector. Basis data keep the literal same sheaf and the same global
mark; no local projection is required to have been glued already. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}

structure NativeActualMarkedScalarBasis (I : Type v) (j : nativeStructureModule X ⟶ T) (e : End T) where
  V : I → X.Opens
  cover : ∀ W : X.Opens, W ≤ ⨆ i : {i : I // V i ≤ W}, V i.val
  project : ∀ i : I, chartSections (V i) T →ₗ[chartRing (V i)] chartRing (V i)
  retract : ∀ (i : I) (a : chartRing (V i)), project i (j.val.app (op (V i)) a) = a
  marked : ∀ (i : I) (x : chartSections (V i) T), j.val.app (op (V i)) (project i x) = evalLinear (V i) T e x

namespace NativeActualMarkedScalarBasis
variable {j : nativeStructureModule X ⟶ T} {e : End T}
variable (B : NativeActualMarkedScalarBasis I j e)

abbrev Below (W : X.Opens) := {i : I // B.V i ≤ W}

theorem section_eq_of_basis {S : X.Modules} (W : X.Opens) (x y : chartSections W S)
    (reads : ∀ i : B.Below W, S.val.map (homOfLE i.property).op x = S.val.map (homOfLE i.property).op y) :
    x = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨S.val.presheaf, S.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i : B.Below W => B.V i.val) W (fun i => homOfLE i.property)
    (B.cover W) x y reads

include B

theorem inclusion_injective (W : X.Opens) :
    Function.Injective (fun a : chartRing W => j.val.app (op W) a) := by
  intro a b h
  apply B.section_eq_of_basis (S:=nativeStructureModule X) W a b
  intro i
  have retraction : Function.LeftInverse (fun x : chartSections (B.V i.val) T => B.project i.val x)
      (fun c : chartRing (B.V i.val) => j.val.app (op (B.V i.val)) c) := B.retract i.val
  apply retraction.injective
  let f : op W ⟶ op (B.V i.val) := (homOfLE i.property).op
  calc
    _ = T.val.map f (j.val.app (op W) a) := PresheafOfModules.naturality_apply j.val f a
    _ = T.val.map f (j.val.app (op W) b) := congrArg (fun x : chartSections W T => T.val.map f x) h
    _ = _ := (PresheafOfModules.naturality_apply j.val f b).symm

theorem projector_fixes_inclusion (W : X.Opens) (a : chartRing W) :
    evalLinear W T e (j.val.app (op W) a) = j.val.app (op W) a := by
  apply B.section_eq_of_basis W
  intro i
  let V := B.V i.val
  let b : chartRing V := (nativeStructureModule X).val.map (homOfLE i.property).op a
  have h := PresheafOfModules.naturality_apply j.val (homOfLE i.property).op a
  change j.val.app (op V) b = T.val.map (homOfLE i.property).op (j.val.app (op W) a) at h
  rw [← evalLinear_restrict W V i.property T e, ← h, ← B.marked i.val]
  exact congrArg (fun r : chartRing V => j.val.app (op V) r) (B.retract i.val b)

#print axioms section_eq_of_basis
#print axioms inclusion_injective
#print axioms projector_fixes_inclusion
end NativeActualMarkedScalarBasis
end HigherReconstruction.D5ActualAffine
end
