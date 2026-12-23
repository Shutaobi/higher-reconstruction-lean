import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HigherReconstruction.D5GeoCechSurface

/-! On the actual section-sheaf, test the original directed Z of the frozen
surface_of_cover, not a second representation up to abstract isomorphism.
The two local projector checks are independent of the value of Z. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Singular Weyl Cech Moment Moment.Transfer
universe u
set_option autoImplicit false

variable {X : Scheme.{u}} {m : ℕ} (V : Fin m → X.Opens) (U : X.Modules)

/-- The literal chart endomorphisms, with the same Finset used in Slots. -/
abbrev OriginalSheafCoverEnd22 (s : Finset (Fin m)) :=
  CategoryTheory.End (U.val.obj (op (s.inf V)))

variable {K : Type u} [Field K] [Algebra (Cartan K) (CategoryTheory.End U)]
  [∀ s, Algebra (Cartan K) (OriginalSheafCoverEnd22 V U s)]
  (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) (CategoryTheory.End U))
  (read : ∀ I : Cech.Intersection m 0, CategoryTheory.End U →ₐ[Cartan K]
    OriginalSheafCoverEnd22 V U I.val)
  {U₂ : X.Modules}
  (j₀ : SheafOfModules.unit X.ringCatSheaf ⟶ U) (p₀ : U ⟶ SheafOfModules.unit X.ringCatSheaf)
  (j₂ : U₂ ⟶ U) (p₂ : U ⟶ U₂)

/-- Once the actual free and bivalent projectors are fixed, the single
bivalent SECTION at the original free unit detects equality of the WHOLE
Z chart endomorphism. No observation/compatibility of Z is assumed. -/
theorem originalSurfaceCoverZFreeSlotIff22
    (t₀ : T.E none = CategoryTheory.End.of (p₀ ≫ j₀))
    (t₂ : T.E (some (1 : Moment.V)) = CategoryTheory.End.of (p₂ ≫ j₂))
    (I : Cech.Intersection m 0)
    (m₀ : read I (T.E none) = CategoryTheory.End.of
      (p₀.val.app (op (I.val.inf V)) ≫ j₀.val.app (op (I.val.inf V))))
    (m₂ : read I (T.E (some (1 : Moment.V))) = CategoryTheory.End.of
      (p₂.val.app (op (I.val.inf V)) ≫ j₂.val.app (op (I.val.inf V)))) :
    let W := op (I.val.inf V)
    let A := Cech.augmentationAlg (OriginalSheafCoverEnd22 V U) read T.Z I
    A = CategoryTheory.End.of (T.Z.asHom.val.app W) ↔
      (p₂.val.app W).hom (A.asHom.hom ((j₀.val.app W).hom (1 : X.ringCatSheaf.val.obj W))) =
        (U₂.unitHomEquiv (j₀ ≫ T.Z.asHom ≫ p₂)).val W := by
  let W := op (I.val.inf V)
  let R := X.ringCatSheaf.val.obj W
  let M := U.val.obj W
  let one₀ : M := (j₀.val.app W).hom (1 : R)
  let phys : CategoryTheory.End U →+* CategoryTheory.End M :=
    { toFun := fun h => CategoryTheory.End.of (h.asHom.val.app W)
      map_one' := rfl, map_mul' := fun _ _ => rfl
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let e₀ := CategoryTheory.End.of (p₀.val.app W ≫ j₀.val.app W)
  let e₂ := CategoryTheory.End.of (p₂.val.app W ≫ j₂.val.app W)
  have ph₀ : phys (T.E none) = e₀ := congrArg phys t₀
  have ph₂ : phys (T.E (some (1 : Moment.V))) = e₂ := congrArg phys t₂
  have scale (r : R) : (j₀.val.app W).hom r = r • one₀ := by
    calc
      _ = (j₀.val.app W).hom (r * 1) := congrArg (j₀.val.app W).hom (mul_one r).symm
      _ = r • one₀ := (j₀.val.app W).hom.map_smul r (1 : R)
  have col (k : CategoryTheory.End U →+* CategoryTheory.End M)
      (k₀ : k (T.E none) = e₀) (k₂ : k (T.E (some (1 : Moment.V))) = e₂) (w : M) :
      (k T.Z).asHom.hom w = (p₀.val.app W).hom w •
        (j₂.val.app W).hom ((p₂.val.app W).hom ((k T.Z).asHom.hom one₀)) := by
    have hr : k T.Z * e₀ = k T.Z := by rw [← k₀, ← map_mul, T.targetZ]
    have hl : e₂ * k T.Z = k T.Z := by rw [← k₂, ← map_mul, T.sourceZ]
    have h := congrArg (fun q : CategoryTheory.End M => q.asHom.hom w) hr
    change (k T.Z).asHom.hom ((j₀.val.app W).hom ((p₀.val.app W).hom w)) =
      (k T.Z).asHom.hom w at h
    have l := congrArg (fun q : CategoryTheory.End M => q.asHom.hom one₀) hl
    change (j₂.val.app W).hom ((p₂.val.app W).hom ((k T.Z).asHom.hom one₀)) =
      (k T.Z).asHom.hom one₀ at l
    calc
      _ = (k T.Z).asHom.hom ((j₀.val.app W).hom ((p₀.val.app W).hom w)) := h.symm
      _ = (k T.Z).asHom.hom ((p₀.val.app W).hom w • one₀) := by rw [scale]
      _ = (p₀.val.app W).hom w • (k T.Z).asHom.hom one₀ :=
        (k T.Z).asHom.hom.map_smul _ _
      _ = _ := congrArg (fun v : M => (p₀.val.app W).hom w • v) l.symm
  change read I T.Z = phys T.Z ↔
    (p₂.val.app W).hom ((read I T.Z).asHom.hom one₀) =
      (p₂.val.app W).hom ((phys T.Z).asHom.hom one₀)
  constructor
  · intro e
    exact congrArg (fun q : CategoryTheory.End M => (p₂.val.app W).hom (q.asHom.hom one₀)) e
  · intro eq
    change (read I T.Z).asHom = (phys T.Z).asHom
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact (col (read I).toRingHom m₀ m₂ w).trans ((congrArg
      (fun v : U₂.val.obj W => (p₀.val.app W).hom w • (j₂.val.app W).hom v) eq).trans
        (col phys ph₀ ph₂ w).symm)

#print axioms originalSurfaceCoverZFreeSlotIff22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
