import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonStrictInverse31
import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonFullTable31

/-! The small-object full subtable covers the unchanged original
literal table up to the actual H⁰ isomorphism. Its two morphisms
are the exact literal permutation classes already constructed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 150000
private abbrev literalFinSkeletonH0Table31 (φ : k →+* A) (f : A) :=
  (Z2.literal φ f).dg
local notation "ℒ" => literalFinSkeletonH0Table31 φ f

private theorem literalFinHZero_left_of_strict31 {Q U : Z2.Label f}
    (a : (ℒ).ZMap Q U 0) (b : (ℒ).ZMap U Q 0)
    (h : (ℒ).m (zero_add (0:ℤ)) b.val a.val = (ℒ).id Q) :
    (ℒ).comp (zero_add (0:ℤ)) (cls ((ℒ).hom U Q) 0 b) (cls ((ℒ).hom Q U) 0 a) = (ℒ).ident Q := by
  have e : (ℒ).zcomp (zero_add (0:ℤ)) b a = ⟨(ℒ).id Q,(ℒ).closed Q⟩ := Subtype.ext h
  exact ((ℒ).comp_cls (zero_add (0:ℤ)) b a).trans (congrArg (cls ((ℒ).hom Q Q) 0) e)

theorem literalFinSkeleton_covers_HZero31 (Q : Z2.Label f) :
    ∃ X : LiteralFiniteIndexFactor31 A f,
      ∃ p : (ℒ).Hom Q (literalFiniteIndexSkeletonLabel31 X) 0,
      ∃ q : (ℒ).Hom (literalFiniteIndexSkeletonLabel31 X) Q 0,
        (ℒ).comp (zero_add (0:ℤ)) q p = (ℒ).ident Q ∧
        (ℒ).comp (zero_add (0:ℤ)) p q = (ℒ).ident (literalFiniteIndexSkeletonLabel31 X) := by
  obtain ⟨X,a,b,h₁,h₂⟩ := literalFinSkeleton_covers_strict31 φ Q
  exact ⟨X,cls ((ℒ).hom _ _) 0 a,cls ((ℒ).hom _ _) 0 b,
    literalFinHZero_left_of_strict31 φ a b h₁,literalFinHZero_left_of_strict31 φ b a h₂⟩

#print axioms literalFinSkeleton_covers_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
