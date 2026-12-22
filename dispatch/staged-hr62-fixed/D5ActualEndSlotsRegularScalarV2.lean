import D5ActualAtlasFiniteFaceRegularScalar
import D5ActualDualTensorFrameBasis
import D5ActualGlobalEndAlgebraScalar
import D5ActualCechNonemptySignedBase
import HigherReconstruction.HAMod

/-! A scalar regular on the actual affine faces is regular on the
same locally free bundle's End slots. Use the genuine chart module's
finite projective dual frame, not freeness of the whole bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem actualFiniteProjective_smul_injective_of_scalar
    [Module.Finite R M] [Module.Projective R M]
    (t : R) (ht : Function.Injective (fun a : R => t * a)) :
    Function.Injective (fun x : M => t • x) := by
  obtain ⟨n, p, q, h⟩ := actualFiniteProjective_has_dualFrame (R := R) (M := M)
  intro x y he
  have hv (j : Fin n) : q j x = q j y := ht (by
    have hx := congrArg (fun z : M => q j z) he
    simpa only [map_smul, smul_eq_mul] using hx)
  calc
    x = ∑ j, q j x • p j := (h x).symm
    _ = ∑ j, q j y • p j := Finset.sum_congr rfl (fun j _ => by rw [hv j])
    _ = y := h y

variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
variable {B : Type u} [CommRing B]

theorem NativeActualCechLocalizedFaces.endFaceScalar_smul_injective
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (t : B) (s : Finset (Fin m)) (hs : s.Nonempty)
    (reg :
      let W := nativeAtlasFiniteIntersection U s
      Function.Injective (fun x : X.presheaf.obj (op W) => (nativeActualOpenBaseScalar a W t : X.presheaf.obj (op W)) * x)) :
    let W := nativeAtlasFiniteIntersection U s
    letI : Module B (NativeActualCechEndSlot U T s) := (nativeActualEndOnOpenBaseAlgebra a W T).toModule
    Function.Injective (fun x : NativeActualCechEndSlot U T s => t • x) := by
  let W := nativeAtlasFiniteIntersection U s
  letI : Module B (NativeActualCechEndSlot U T s) := (nativeActualEndOnOpenBaseAlgebra a W T).toModule
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  let N := chartSections W T
  letI : Module.Finite A N := P.fin s hs
  letI : Module.Projective A N := P.proj s hs
  let b : A := nativeActualOpenBaseScalar a W t
  have hN := actualFiniteProjective_smul_injective_of_scalar (R := A) (M := N) b reg
  intro f g e
  apply LinearMap.ext
  intro x
  apply hN
  have h := congrArg (fun z : NativeActualCechEndSlot U T s => z x) e
  change b • f x = b • g x at h
  exact h

theorem NativeActualCechLocalizedFaces.endSlots_scalar_regular
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (t : B)
    (initial : ∀ j : Fin m,
      let V := nativeAtlasFiniteIntersection U {j}
      Function.Injective (fun x : X.presheaf.obj (op V) => (nativeActualOpenBaseScalar a V t : X.presheaf.obj (op V)) * x))
    (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      (nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T).toModule
    Time.Regular t (Slots (NativeActualCechEndSlot U T) n) := by
  let E := NativeActualCechEndSlot U T
  letI : ∀ s, Module B (E s) := fun s =>
    (nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T).toModule
  intro f g h
  funext s
  have hn := orderedCechIntersection_nonempty s
  exact P.endFaceScalar_smul_injective a t s.val hn (P.faceScalar_mul_injective a t initial s.val hn)
    (congrArg (fun x : Slots E n => x s) h)

#print axioms actualFiniteProjective_smul_injective_of_scalar
#print axioms NativeActualCechLocalizedFaces.endFaceScalar_smul_injective
#print axioms NativeActualCechLocalizedFaces.endSlots_scalar_regular
end HigherReconstruction.D5ActualAffine
end
