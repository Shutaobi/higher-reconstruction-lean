import HigherReconstruction.HHSharpGap
import HigherReconstruction.HHCOSCutCompare

/-!
# The common section is an actual labelled dg isomorphism

A gap in the grading gives concentration of the actual good quotients.
Here their canonical algebra comparisons determine a strict dg map and
its strict inverse; the one-edge zigzag acts by the prescribed H⁰ label.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHPrimitive
open DGSide

namespace Grading
variable {S T : Type u} [Ring S] [Algebra k S] [Ring T] [Algebra k T]
  {D : Grading k Q R} {E : Grading k T S} {c : ℤ}
  (φ : R ≃ₐ[k] S) (u : D.Concentrated c) (v : E.Concentrated c)

def link : StrictDG (D.side.truncW c) (D.side.truncD c)
    (E.side.truncW c) (E.side.truncD c) where
  alg := ((D.cutEquiv u).trans (φ.trans (E.cutEquiv v).symm)).toAlgHom
  grade := by
    intro i x hx
    by_cases z : i=0
    · rw [z,v.choose_spec.2.2.1];trivial
    rw [u.choose_spec.2.2.2 i z,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  chain x := by
    rw [u.choose_spec.2.1,v.choose_spec.2.1,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem link_roundtrip :
    (link φ u v).thenMap (link φ.symm v u) = StrictDG.ident _ _ := by
  apply StrictDG.ext
  intro x
  exact ((D.cutEquiv u).trans (φ.trans (E.cutEquiv v).symm)).symm_apply_apply x

theorem link_quasi : (link φ u v).QuasiIso := by
  intro i
  have left : Function.LeftInverse ((link φ.symm v u).onH i) ((link φ u v).onH i) := by
    intro x
    rw [← StrictDG.thenMap_H,link_roundtrip,StrictDG.ident_H]
  have right : Function.RightInverse ((link φ.symm v u).onH i) ((link φ u v).onH i) := by
    intro x
    have eq := link_roundtrip φ.symm v u
    rw [AlgEquiv.symm_symm] at eq
    rw [← StrictDG.thenMap_H,eq,StrictDG.ident_H]
  exact ⟨left.injective,right.surjective⟩

theorem link_label (h : c ≤ 0) (x : D.side.Trunc c) :
    E.side.truncπ h ((link φ u v).alg x) = φ (D.side.truncπ h x) :=
  (E.cutEquiv v).apply_symm_apply (φ (D.cutEquiv u x))

def path : COS.Zigzag (COS.truncated D.side c) (COS.truncated E.side c) :=
  .fwd (.nil _) ⟨link φ u v,link_quasi φ u v⟩

theorem label (h : c ≤ 0) : COS.Reads φ h (path φ u v) := by
  intro z
  obtain ⟨x,rfl⟩ := (At.boundaries (D.side.truncW c) (D.side.truncD c) 0).mkQ_surjective z
  rw [path,COS.Zigzag.equiv_fwd,COS.Zigzag.equiv_nil,LinearEquiv.trans_apply,
    LinearEquiv.refl_apply,COS.Edge.equiv_apply]
  exact link_label φ u v h x.val

include u v in
theorem cut_over (h : c ≤ 0) : COS.CutOver φ D.side E.side h := ⟨_,label φ u v h⟩

end Grading

end HigherReconstruction.HHSharp
