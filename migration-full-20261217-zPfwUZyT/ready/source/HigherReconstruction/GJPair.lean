import HigherReconstruction.GJData
import HigherReconstruction.D5GeoMomentConstant

/-!
# Marked stable comparison along the canonical central time correction
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]



variable {d : K} {N : Type u} [AddCommGroup N] [Module (Local.BaseRing d) N]
    [Module K N] [IsScalarTower K (Local.BaseRing d) N]
    {s : Symbols (Stable (Local.BaseRing c) M)} {t : Symbols (Stable (Local.BaseRing d) N)}

/-- The middle map is forced to be the explicit ordered lift. The two
outside changes of coordinates retain the original disk inclusions.
The middle map need not be K[[t]]-linear. -/
def Compared (s : Symbols (Stable (Local.BaseRing c) M))
    (t : Symbols (Stable (Local.BaseRing d) N)) : Prop :=
  ∃ (g : Stable (Local.BaseRing c) M ≃ₐ[K] Stable (Local.BaseRing d) N)
    (F : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)
    (G : Stable (Local.BaseRing d) N ≃ₐ[K] Disk.Quot d),
    Matches s F ∧ Matches t G ∧
    (∀ i, g (s.vertex i) = t.vertex i) ∧
    (∀ x, G (g x) = (Disk.compare c d).iso (F x)) ∧
    (∀ x n, G (g x) ∈ depth (Weyl.diskArc d) n ↔ F x ∈ depth (Weyl.diskArc c) n) ∧
    (∀ y n, F (g.symm y) ∈ depth (Weyl.diskArc c) n ↔ G y ∈ depth (Weyl.diskArc d) n)

theorem compare_models (h : Identified s) (k : Identified t) : Compared s t := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := k
  let φ := Disk.compare c d
  let g := (F.trans φ.iso).trans G.symm
  have hd (x : Stable (Local.BaseRing c) M) : G (g x) = φ.iso (F x) := by
    exact G.apply_symm_apply (φ.iso (F x))
  refine ⟨g,F,G,hF,hG,?_,hd,?_,?_⟩
  · intro i
    apply G.injective
    rw [hd,hF.1,hG.1,φ.marked]
  · intro x n
    rw [hd]
    exact φ.jets _ _
  · intro y n
    have z := (φ.jets (F (g.symm y)) n).symm
    rwa [←hd,g.apply_symm_apply] at z

#print axioms compare_models
end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

