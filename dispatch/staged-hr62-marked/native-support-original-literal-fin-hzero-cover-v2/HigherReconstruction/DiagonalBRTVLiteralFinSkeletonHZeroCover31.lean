import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonFixedMatch31
import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonFullTable31

/-! Whole H⁰ coverage by the actual small full table, using the
already checked *fixed normalized code* Match. This exports the two
genuine inverse equalities on the original literal model; no
permutation proof or τ construction is repeated here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] {f : A} (φ : k →+* A)
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
private abbrev literalFinSkeletonH0Table31 (φ : k →+* A) (f : A) := (Z2.literal φ f).dg
local notation "ℒ" => literalFinSkeletonH0Table31 φ f

theorem literalFinSkeleton_covers_HZero31 (Q : Z2.Label f) :
    ∃ X : (literalFinSkeletonFullCategory31 φ f).Obj,
      ∃ p : (ℒ).Hom Q (literalFiniteIndexSkeletonLabel31 X) 0,
      ∃ q : (ℒ).Hom (literalFiniteIndexSkeletonLabel31 X) Q 0,
        (ℒ).comp (zero_add (0:ℤ)) q p = (ℒ).ident Q ∧
        (ℒ).comp (zero_add (0:ℤ)) p q = (ℒ).ident (literalFiniteIndexSkeletonLabel31 X) :=
  let t := literalFinSkeleton_fixedMatch31 φ Q
  ⟨literalFiniteIndexNormalizeFactor31 Q.down,Table.degreeZero t.g,Table.degreeZero t.f,t.fg,t.gf⟩

#print axioms literalFinSkeleton_covers_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
