import HR67SameFMarkedGlobalEndEquiv
import HigherReconstruction.PeifferStable

/-! Use the natural evaluation of Van den Bergh 3.2.10 on the same
supplied marked generator. The native q after that evaluation is
surjective; its kernel is precisely the finite sums of geometric
factorizations T → O_X → T. This concerns the original q and the same
actual complement, not a different module or an abstract End algebra.
Evaluation bijectivity remains the named geometric input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory FiniteQuotient
universe u

/-- The additive closure of the actual composites through the chosen
structure sheaf. In particular only finite sums are permitted. -/
inductive NativeSameFThroughStructure {X : Scheme.{u}} (T : X.Modules) : End T → Prop
  | zero : NativeSameFThroughStructure T 0
  | factor (v : T ⟶ nativeStructureModule X) (w : nativeStructureModule X ⟶ T) :
      NativeSameFThroughStructure T (End.of (v ≫ w))
  | add (x y : End T) : NativeSameFThroughStructure T x → NativeSameFThroughStructure T y →
      NativeSameFThroughStructure T (x + y)

private theorem sameFThroughStructure_sandwich {X : Scheme.{u}} {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (x y : End T) :
    NativeSameFThroughStructure T (x * End.of (p ≫ j) * y) := by
  have h : End.of ((y ≫ p) ≫ (j ≫ x)) = x * End.of (p ≫ j) * y := by
    change (y ≫ p) ≫ (j ≫ x) = y ≫ (p ≫ j) ≫ x
    simp only [Category.assoc]
  rw [← h]
  exact NativeSameFThroughStructure.factor (y ≫ p) (j ≫ x)

private theorem sameFThroughStructure_factor_asProduct {X : Scheme.{u}} {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) (v : T ⟶ nativeStructureModule X) (w : nativeStructureModule X ⟶ T) :
    End.of (v ≫ w) = End.of (p ≫ w) * End.of (p ≫ j) * End.of (v ≫ j) := by
  change v ≫ w = (v ≫ j) ≫ (p ≫ j) ≫ (p ≫ w)
  calc
    _ = v ≫ (j ≫ p) ≫ (j ≫ p) ≫ w := by simp only [split, Category.id_comp]
    _ = _ := by simp only [Category.assoc]

-- Elaborate the reverse half on its checked codomain B, before replacing B
-- by the dependent original quotient A. Here no original algebra/scalar
-- dictionary is unfolded during the factor and addition inductions.
private theorem sameFThroughStructure_map_zero {X : Scheme.{u}} {T : X.Modules}
    {B : Type u} [Ring B]
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) (Q : End T →+* B)
    (hQ : Q (End.of (p ≫ j)) = 0) {x : End T}
    (h : NativeSameFThroughStructure T x) : Q x = 0 := by
  induction h with
  | zero => exact Q.map_zero
  | factor v w =>
    let l : End T := End.of (p ≫ w)
    let r : End T := End.of (v ≫ j)
    let e : End T := End.of (p ≫ j)
    have hf : End.of (v ≫ w) = l * e * r :=
      sameFThroughStructure_factor_asProduct j p split v w
    have he : Q e = 0 := hQ
    calc
      Q (End.of (v ≫ w)) = Q (l * e * r) := congrArg (fun z : End T => Q z) hf
      _ = Q (l * e) * Q r := Q.map_mul (l * e) r
      _ = (Q l * Q e) * Q r := congrArg (fun z : B => z * Q r) (Q.map_mul l e)
      _ = 0 := by rw [he, mul_zero, zero_mul]
  | add x y _ _ ihx ihy =>
    calc
      Q (x + y) = Q x + Q y := Q.map_add x y
      _ = 0 := by rw [ihx, ihy, add_zero]

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
  {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
  (split : j ≫ p = 𝟙 _) (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))
  (k : Type u) [Field k] [Algebra k R]

theorem nativeSameFMarkedGlobalEnd_nativeQuotientPresentation
    (evaluation : let a := nativeActualContractionGammaHom f
      letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
      Function.Bijective (nativeActualGlobalEndPush a T)) :
    let a := nativeActualContractionGammaHom f
    let M := NativeActualGlobalSections S.summand
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
    letI : Module k M := Module.compHom M (algebraMap k R)
    letI : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
    let q := (Standard.C R M).read k
    Function.Surjective (fun z : End T => q (τ z)) ∧
      ∀ z : End T, q (τ z) = 0 ↔ NativeSameFThroughStructure T z := by
  let a := nativeActualContractionGammaHom f
  let M := NativeActualGlobalSections S.summand
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
  letI : Module k M := Module.compHom M (algebraMap k R)
  letI : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let G := Module.End R (R × M)
  let τ : End T ≃ₐ[R] G := nativeSameFMarkedGlobalEndEquiv f topIso j p split S evaluation
  let C := Standard.C R M
  let A := C.A k
  let e : G := C.e
  let e₀ : End T := End.of (p ≫ j)
  let q : G →ₐ[k] A := C.read k
  let Q : End T →+* A := q.toRingHom.comp τ.toAlgHom.toRingHom
  have H : HigherReconstruction.BalancedModel.QuotientBy q e := C.laws k
  have hE : τ e₀ = e :=
    nativeSameFMarkedGlobalEndPush_free_mark f topIso j p split S
  have hE' : τ.symm e = e₀ :=
    (congrArg (fun x : G => τ.symm x) hE).symm.trans (τ.symm_apply_apply e₀)
  have hkill : Q e₀ = 0 := (congrArg (fun x : G => q x) hE).trans H.kills
  change Function.Surjective Q ∧ ∀ z : End T, Q z = 0 ↔ NativeSameFThroughStructure T z
  refine ⟨H.onto.comp τ.surjective, ?_⟩
  intro z
  constructor
  · intro hz
    have h0 : NativeSameFThroughStructure T (τ.symm (0 : G)) := by
      rw [map_zero]
      exact NativeSameFThroughStructure.zero
    have hterm (x y : G) : NativeSameFThroughStructure T (τ.symm (x * e * y)) := by
      rw [map_mul, map_mul, hE']
      exact sameFThroughStructure_sandwich j p (τ.symm x) (τ.symm y)
    have hadd (x y : G)
        (hx : NativeSameFThroughStructure T (τ.symm x))
        (hy : NativeSameFThroughStructure T (τ.symm y)) :
        NativeSameFThroughStructure T (τ.symm (x + y)) := by
      rw [map_add]
      exact NativeSameFThroughStructure.add _ _ hx hy
    have h := H.sums (fun w : G => NativeSameFThroughStructure T (τ.symm w))
      h0 hterm hadd (τ z) (show q (τ z) = 0 from hz)
    exact τ.symm_apply_apply z ▸ h
  · intro h
    exact sameFThroughStructure_map_zero j p split Q hkill h

#print axioms nativeSameFMarkedGlobalEnd_nativeQuotientPresentation
end HigherReconstruction.D5ActualAffine
end
