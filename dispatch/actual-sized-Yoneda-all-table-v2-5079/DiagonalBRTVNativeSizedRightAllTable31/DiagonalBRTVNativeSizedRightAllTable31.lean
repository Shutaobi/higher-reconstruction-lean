import HigherReconstruction.DiagonalBRTVNativeSizedRightLeibniz31
import HigherReconstruction.DiagonalEnhancementRoute

/-! The actual enriched category of right modules in the native Table universes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalWeights DiagonalNativeSizedRight31
universe u
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k}
variable {X Y Z : ModuleR Q} {p q n : ℤ}

def sizedRightComp31 (e : p+q=n) :
    (maps Y Z).X p →ₗ[k] (maps X Y).X q →ₗ[k] (maps X Z).X n where
  toFun f := {
    toFun := times e f
    map_add' := times_add e f
    map_smul' c g := by
      apply graded_ext
      intro T r b h x
      exact map_smul (f.val T (q+r) b ⟨by omega⟩) c _ }
  map_add' _ _ := by apply LinearMap.ext; intro; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro; rfl

/-- The dg category of all right modules, with no derived
localization. Ordinary Hom here is the full enriched Hom. -/
def sizedRightAllTable31 (Q : Source.{u,u+1,u+1} k) : Table.{u,u+1,u+2} k (ModuleR Q) where
  hom := maps
  id := one
  m := sizedRightComp31
  closed X := closed_d (Natural.id X)
  unit x := ⟨one_times x,times_one x⟩
  assoc e h f g t := times_assoc e h rfl (by omega) f g t
  leibniz e f g := times_d e f g

def sizedRightCategory31 (Q : Source.{u,u+1,u+1} k) : HigherReconstruction.PointRecovery.Morita.Category.{u,u+1,u+2} k := ⟨ModuleR Q,sizedRightAllTable31 Q⟩

#print axioms sizedRightAllTable31
#print axioms sizedRightCategory31
end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
