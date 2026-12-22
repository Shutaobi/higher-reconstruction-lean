import HigherReconstruction.DiagonalBRTVLiteralFreeLineFactor31

/-! A genuine closed map through the original literal free-line
factorization is null-homotopic. The primitive is z·h_line·y. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {B : Type v} [CommRing B] {f : B}
variable (φ : k →+* B) {Q T : Label f}
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private abbrev freeLineCompositeTable31 (φ : k →+* B) (f : B) := (literal φ f).dg
local notation "ℒ" => freeLineCompositeTable31 φ f
local notation "X₀" => freeLineLabel31 f

def freeLineCompositeHomotopy31 (y : (ℒ).ZMap Q X₀ 0) (z : (ℒ).ZMap X₀ T 0) :
    ((ℒ).hom Q T).X (-1) :=
  (ℒ).m (show (0:ℤ)+(-1)=(-1) by decide) z.val
    ((ℒ).m (show (-1:ℤ)+0=(-1) by decide) (freeLineLiteralHomotopy31 φ f) y.val)

theorem freeLineComposite_boundary31 (y : (ℒ).ZMap Q X₀ 0) (z : (ℒ).ZMap X₀ T 0) :
    ((ℒ).hom Q T).d (-1) (freeLineCompositeHomotopy31 φ y z) =
      ((ℒ).zcomp (zero_add (0:ℤ)) z y).val := by
  let u : ((ℒ).hom Q X₀).X (-1) :=
    (ℒ).m (show (-1:ℤ)+0=(-1) by decide) (freeLineLiteralHomotopy31 φ f) y.val
  have hu : ((ℒ).hom Q X₀).d (-1) u = y.val := by
    change ((ℒ).hom Q X₀).d (-1) ((ℒ).m (show (-1:ℤ)+0=(-1) by decide)
      (freeLineLiteralHomotopy31 φ f) y.val) = y.val
    rw [(ℒ).leibniz,freeLineLiteralHomotopy_d31 φ f,y.property,map_zero,DiagonalEnriched.twist_zero,add_zero]
    exact ((ℒ).unit y.val).1
  change ((ℒ).hom Q T).d (-1) ((ℒ).m (show (0:ℤ)+(-1)=(-1) by decide) z.val u) =
    ((ℒ).zcomp (zero_add (0:ℤ)) z y).val
  rw [(ℒ).leibniz,z.property,map_zero,LinearMap.zero_apply,zero_add,hu]
  rfl

#print axioms freeLineCompositeHomotopy31
#print axioms freeLineComposite_boundary31
end HigherReconstruction.PointRecovery.Morita.Z2
end
