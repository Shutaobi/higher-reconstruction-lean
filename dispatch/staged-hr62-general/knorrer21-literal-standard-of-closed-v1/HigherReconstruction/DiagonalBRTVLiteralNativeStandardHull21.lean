import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21
import HigherReconstruction.DiagonalBRTVNativeTestFixedStandardCone21

/-! The literal MF hull has exactly the closure operations of its
standard block cones. The specified original first arrow is kept
throughout. No third-arrow convention is identified. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalStandardHullTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalStandardHullTable21 φ f

theorem literalNativeTest_match_standardClosed21 {X Y Z : Label f}
    (t : (L₀).Test X Y Z) (ht : t.represents) :
    Nonempty ((L₀).Match (literalStandardConeOfClosed21 φ t.f) Z) :=
  (literalStandardTestOfClosed21 φ t.f).match_of_sameClosed31 t
    (literalStandardTestOfClosed_first21 φ t.f).symm (literalStandardTestOfClosed_represents21 φ t.f) ht

theorem literalNativeHull_iff_standardCones21 (K X : Label f) :
    (L₀).Hull K X ↔
      ∀ P : Label f → Prop,
        (∀ {Q T : Label f} {n : ℤ}, (L₀).GrSplit Q T n → P T → P Q) →
        (∀ {Q T : Label f} (x : (L₀).ZMap Q T 0), P Q → P T → P (literalStandardConeOfClosed21 φ x)) →
        P K → P X :=
  Table.nativeTestHull_iff_fixedStandardCones21 (L₀)
    (fun {_ _} x => literalStandardConeOfClosed21 φ x)
    (fun {_ _} x => literalStandardCone_hasCone21 φ x) K X

#print axioms literalNativeTest_match_standardClosed21
#print axioms literalNativeHull_iff_standardCones21
end HigherReconstruction.PointRecovery.Morita.Z2
end
