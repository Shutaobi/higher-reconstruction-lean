import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftCochainAug31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftFiniteSupport31

/-! Package the native finite statement on the actual good shift and
its exact original augmentation. Only the two globally quantified row
clauses are left to a separate witness; the degree cutoff follows from
the same finite ambient cap. No derived Ext or dimension predicate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u

structure NativeAugmentedBoundedInjectiveCochain31 {R : Type u} [CommRing R]
    (G : Cochain.{u,u} R) (η : R →ₗ[R] G.X 0) (d : ℕ) : Prop where
  aug_injective : Function.Injective η
  aug_exact : Function.Exact η (G.d 0)
  term_injective : ∀ i : ℤ, Module.Injective R (G.X i)
  succ_exact : ∀ j : ℕ, Function.Exact (G.d (Int.ofNat j)) (G.d (Int.ofNat j+1))
  negative : ∀ j : ℕ, Subsingleton (G.X (Int.negSucc j))
  above : ∀ j : ℕ, d < j → Subsingleton (G.X (Int.ofNat j))

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} [Fintype I]

abbrev actualFibreFiniteGoodShiftCochain31 (s : Fibre k R F) (a : Affine F) :
    Cochain.{u,u} R :=
  actualFibreQuotientHomGoodShiftCochain31 s (actualAmbientFiniteSelfInjectiveCochain31 a)

def actualFibreFiniteGoodShiftAug31 (s : Fibre k R F) (a : Affine F) :
    R →ₗ[R] (actualFibreFiniteGoodShiftCochain31 s a).X 0 :=
  actualFibreQuotientHomGoodShiftCochainAug31 s a (actualAmbientFiniteSelfInjectiveCochain31 a)
    (actualAmbientFiniteSelfInjectiveAug31 a) (actualAmbientFiniteSelfInjectiveAug_mono31 a)
    (actualAmbientFiniteSelfInjectiveAug_exact31 a)
    (actualAmbientFiniteSelfInjectiveCochain_succExact31 a 0)
    (actualAmbientFiniteSelfInjectiveCochain_term31 a 0)

theorem actualFibreFiniteGoodShiftAug_read31 (s : Fibre k R F) (a : Affine F)
    (z : DiagonalClasses.cycles (actualFibreQuotientHomCochain31 s
      (actualAmbientFiniteSelfInjectiveCochain31 a)) (0+1)) {r : R}
    (hr : actualFibreCoextendDegreeOneRead31 s (actualAmbientFiniteSelfInjectiveCochain31 a)
      (actualAmbientFiniteSelfInjectiveAug31 a) z.val r) :
    actualFibreFiniteGoodShiftAug31 s a r =
      (LinearMap.range ((actualFibreQuotientHomCochain31 s
        (actualAmbientFiniteSelfInjectiveCochain31 a)).d 0)).mkQ z.val :=
  actualFibreQuotientHomGoodShiftCochainAug_read31 s a (actualAmbientFiniteSelfInjectiveCochain31 a)
    (actualAmbientFiniteSelfInjectiveAug31 a) (actualAmbientFiniteSelfInjectiveAug_mono31 a)
    (actualAmbientFiniteSelfInjectiveAug_exact31 a)
    (actualAmbientFiniteSelfInjectiveCochain_succExact31 a 0)
    (actualAmbientFiniteSelfInjectiveCochain_term31 a 0) z hr

theorem actualFibreFiniteGoodShiftPackage_of_rows31 (s : Fibre k R F) (a : Affine F)
    (d : ℕ) (hcard : Fintype.card I ≤ d+1)
    (hi : ∀ i : ℤ, Module.Injective R ((actualFibreFiniteGoodShiftCochain31 s a).X i))
    (he : ∀ j : ℕ,
      Function.Exact ((actualFibreFiniteGoodShiftCochain31 s a).d (Int.ofNat j))
        ((actualFibreFiniteGoodShiftCochain31 s a).d (Int.ofNat j+1))) :
    NativeAugmentedBoundedInjectiveCochain31 (actualFibreFiniteGoodShiftCochain31 s a)
      (actualFibreFiniteGoodShiftAug31 s a) d where
  aug_injective :=
    actualFibreQuotientHomGoodShiftCochainAug_injective31 s a (actualAmbientFiniteSelfInjectiveCochain31 a)
      (actualAmbientFiniteSelfInjectiveAug31 a) (actualAmbientFiniteSelfInjectiveAug_mono31 a)
      (actualAmbientFiniteSelfInjectiveAug_exact31 a)
      (actualAmbientFiniteSelfInjectiveCochain_succExact31 a 0)
      (actualAmbientFiniteSelfInjectiveCochain_term31 a 0)
  aug_exact :=
    actualFibreQuotientHomGoodShiftCochainAug_exact31 s a (actualAmbientFiniteSelfInjectiveCochain31 a)
      (actualAmbientFiniteSelfInjectiveAug31 a) (actualAmbientFiniteSelfInjectiveAug_mono31 a)
      (actualAmbientFiniteSelfInjectiveAug_exact31 a)
      (actualAmbientFiniteSelfInjectiveCochain_succExact31 a 0)
      (actualAmbientFiniteSelfInjectiveCochain_term31 a 0)
  term_injective := hi
  succ_exact := he
  negative := actualFibreQuotientHomGoodShiftCochain_negative31 s
    (actualAmbientFiniteSelfInjectiveCochain31 a)
  above := fun j hj => actualFibreQuotientHomGoodShiftFiniteAmbient_above31 s a d j hcard hj

#print axioms actualFibreFiniteGoodShiftAug31
#print axioms actualFibreFiniteGoodShiftAug_read31
#print axioms actualFibreFiniteGoodShiftPackage_of_rows31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
