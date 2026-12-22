import HigherReconstruction.HHSharpSide
import HigherReconstruction.HHBarWindowAugment
import HigherReconstruction.HHCOSPath

/-!
# Zero differential: actual good cuts and cohomology layers

We only claim a section is concentrated when there is a genuine gap in
its grading. The conclusion describes the canonical algebra map of the
quotient by the cut ideal, not just equality of dimensions.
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

open DGSide
open HigherReconstruction.HHPrimitive.COS

namespace Grading
variable (D : Grading k Q R)

def ZeroPart : Prop :=
  Function.Surjective D.π ∧ ∀ x ∈ D.W 0, D.π x = 0 → x = 0

def Gap (c : ℤ) : Prop := ∀ i, c ≤ i → i < 0 → D.W i = ⊥

def Concentrated (c : ℤ) : Prop :=
  ∃ h : c ≤ 0, Function.Bijective (D.side.truncπ h) ∧ D.side.truncD c = 0 ∧
    D.side.truncW c 0 = ⊤ ∧ ∀ i, i ≠ 0 → D.side.truncW c i = ⊥

theorem off {c : ℤ} (h : D.Gap c) (i : ℤ) (ne : i ≠ 0) :
    D.side.truncW c i = ⊥ := by
  rcases lt_or_ge i c with l|l
  · exact D.side.trunc_below c l
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [truncW,weight_eq,h i l lt,Submodule.map_bot]
  exact D.side.trunc_above c gt

theorem whole {c : ℤ} (h : D.Gap c) : D.side.truncW c 0 = ⊤ := by
  apply top_unique
  rw [← D.side.trunc_spans c]
  apply iSup_le
  intro i
  by_cases e : i=0
  · rw [e]
  rw [D.off h _ e]
  exact bot_le

theorem concentrated {c : ℤ} (h : c ≤ 0) (g : D.Gap c) (z : D.ZeroPart) :
    D.Concentrated c := by
  refine ⟨h,⟨?_,?_⟩,?_,D.whole g,D.off g⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have mem : x ∈ D.side.truncW c 0 := by rw [D.whole g]; trivial
    obtain ⟨y,hy,rfl⟩ := D.side.trunc_repr c mem
    rw [D.side.truncπ_mk] at hx
    rw [D.weight_eq] at hy
    rw [z.2 y hy hx,map_zero]
  · intro r
    obtain ⟨x,hx⟩ := z.1 r
    exact ⟨D.side.projCut c x,(D.side.truncπ_mk h x).trans hx⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := D.side.projCut_surj c x
    rw [D.side.truncD_mk,D.zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

def cutEquiv {c : ℤ} (h : D.Concentrated c) : D.side.Trunc c ≃ₐ[k] R :=
  AlgEquiv.ofBijective _ h.choose_spec.1

def layer (i : ℤ) : H (HigherReconstruction.HHPrimitive.COS.side D.side) i ≃ₗ[k] D.W i := by
  let E := At.cycles D.side.weight D.side.dQ i
  let B := At.boundaries D.side.weight D.side.dQ i
  have mb : Function.Bijective B.mkQ := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,B.mkQ_surjective⟩
    intro x h
    obtain ⟨y,_,e⟩ := (At.zero_iff x).mp h
    exact Subtype.ext (e.symm.trans (LinearMap.congr_fun D.zero y))
  let f : E →ₗ[k] D.W i := E.subtype.codRestrict _ (fun x => by
    rw [← D.weight_eq]
    exact x.property.1)
  have mf : Function.Bijective f := by
    refine ⟨fun x y e => Subtype.ext (congrArg (fun z : D.W i => z.val) e),fun y => ?_⟩
    have m : y.val ∈ D.side.weight i := by rw [D.weight_eq]; exact y.property
    exact ⟨⟨y.val,m,LinearMap.mem_ker.mpr (LinearMap.congr_fun D.zero y.val)⟩,rfl⟩
  exact (LinearEquiv.ofBijective _ mb).symm.trans (LinearEquiv.ofBijective _ mf)

theorem no_path {T R' : Type u} [Ring T] [Algebra k T] [Ring R'] [Algebra k R']
    (E : Grading k T R') (i : ℤ) (van : D.W i = ⊥) (nz : ∃ x ∈ E.W i, x ≠ 0) :
    ¬ Nonempty (Zigzag (HigherReconstruction.HHPrimitive.COS.side D.side) (HigherReconstruction.HHPrimitive.COS.side E.side)) := by
  rintro ⟨p⟩
  let v := ((D.layer i).symm.trans (p.equiv i)).trans (E.layer i)
  obtain ⟨y,hy,ne⟩ := nz
  obtain ⟨x,hx⟩ := v.surjective ⟨y,hy⟩
  have z : x = 0 := by
    have hx' : x.val ∈ (⊥ : Submodule k Q) := (le_of_eq van) x.property
    rw [Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  rw [z,map_zero] at hx
  exact ne (congrArg Subtype.val hx.symm)

end Grading

end HigherReconstruction.HHSharp
