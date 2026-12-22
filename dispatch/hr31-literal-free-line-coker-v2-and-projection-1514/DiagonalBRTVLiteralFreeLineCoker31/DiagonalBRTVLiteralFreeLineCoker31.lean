import HigherReconstruction.DiagonalBRTVLiteralFreeLineFactor31
import HigherReconstruction.DiagonalBRTVEntryCok

/-!
The odd-to-even map of the actual rank-one factor has even
coordinate f times the odd coordinate. The ordinary cokernel
over the specified original fibre R is R itself via the given π.
-/
noncomputable section
open scoped BigOperators
universe u v

namespace HigherReconstruction.PointRecovery.Morita.Z2
variable {A : Type v} [CommRing A]

def freeLineEvenVector31 (x : A) : freeLineShape31.part A 0 :=
  ⟨(fun i : Bool => if i then 0 else x), by
    intro i h
    change Bool at i
    cases i with
    | false => exact False.elim (h (by decide))
    | true => rfl⟩

def freeLineOddVector31 (x : A) : freeLineShape31.part A (-1) :=
  ⟨(fun i : Bool => if i then x else 0), by
    intro i h
    change Bool at i
    cases i with
    | false => rfl
    | true => exact False.elim (h (by decide))⟩

theorem freeLine_d₁_coord31 (f : A) (x : (freeLineFactor31 f).size.part A (-1)) :
    ((freeLineFactor31 f).d₁ x).val false = f * x.val true := by
  change (∑ j : Bool, freeLineMatrix31 f false j * x.val j) = f * x.val true
  simp [freeLineMatrix31]

#print axioms freeLine_d₁_coord31
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
local notation "Q₀" => Z2.freeLineFactor31 F

def freeLineEntryMap31 : (s.entryCok Q₀).M →ₗ[R] R := by
  letI : Module (P k I) R := Module.compHom R s.π.toRingHom
  let r : (Q₀).size.part (P k I) 0 →ₗ[P k I] R :=
    { toFun := fun x => s.π (x.val false)
      map_add' := fun x y => by
        change s.π (x.val false + y.val false) = s.π (x.val false) + s.π (y.val false)
        exact map_add _
          (x.val false) (y.val false)
      map_smul' := fun a x => by
        change s.π (a * x.val false) = s.π a * s.π (x.val false)
        exact map_mul _ a (x.val false) }
  have hF : s.π F = 0 := (s.eq_zero F).mpr (Ideal.subset_span (by simp))
  have hr : LinearMap.range (Q₀).d₁ ≤ LinearMap.ker r := by
    rintro _ ⟨x,rfl⟩
    change s.π (((Q₀).d₁ x).val false) = 0
    rw [Z2.freeLine_d₁_coord31, map_mul, hF, zero_mul]
  let l : (Q₀).cok →ₗ[P k I] R := (LinearMap.range (Q₀).d₁).liftQ r hr
  refine { toFun := l, map_add' := l.map_add, map_smul' := ?_ }
  intro a x
  obtain ⟨q,rfl⟩ := s.onto a
  change l (s.act (s.π q) x) = s.π q * l x
  rw [s.act_eq (Q₀).killed q x]
  exact l.map_smul q x

theorem freeLineEntryMap_mk31 (x : (Q₀).size.part (P k I) 0) :
    freeLineEntryMap31 s ((LinearMap.range (Q₀).d₁).mkQ x) = s.π (x.val false) := rfl

theorem freeLineEntryMap_bijective31 : Function.Bijective (freeLineEntryMap31 s) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨v,rfl⟩ := (LinearMap.range (Q₀).d₁).mkQ_surjective x
    intro hv
    change s.π (v.val false) = 0 at hv
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp ((s.eq_zero (v.val false)).mp hv)
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let y : (Q₀).size.part (P k I) (-1) := Z2.freeLineOddVector31 a
    refine ⟨y, ?_⟩
    apply Subtype.ext
    funext j
    change Bool at j
    cases j with
    | false =>
      change (((Q₀).d₁ y).val false) = v.val false
      have hy : y.val true = a := rfl
      rw [Z2.freeLine_d₁_coord31, hy]
      exact ha.symm
    | true =>
      have ht : (2:ℤ)*((0+(Q₀).size.w true)/2) ≠ 0+(Q₀).size.w true := by
        change (0:ℤ) ≠ 1
        decide
      exact (((Q₀).d₁ y).property true ht).trans (v.property true ht).symm
  · intro r
    obtain ⟨a,rfl⟩ := s.onto r
    let x : (Q₀).size.part (P k I) 0 := Z2.freeLineEvenVector31 a
    exact ⟨(LinearMap.range (Q₀).d₁).mkQ x, (freeLineEntryMap_mk31 s x).trans (by rfl)⟩

def freeLineEntryIso31 : (s.entryCok Q₀).M ≃ₗ[R] R :=
  LinearEquiv.ofBijective (freeLineEntryMap31 s) (freeLineEntryMap_bijective31 s)

#print axioms freeLineEntryMap31
#print axioms freeLineEntryMap_mk31
#print axioms freeLineEntryMap_bijective31
#print axioms freeLineEntryIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
