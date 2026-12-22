import HigherReconstruction.HHSharpMinimal

/-!
# Precisely where a minimal map fails to extend

Every common concentrated section has an actual two-sided strictly
unital A∞ isomorphism over the fixed algebra map. A discrepancy in one
graded layer forbids *any* full isomorphism, even before asking to lift
the given one. Neither direction calls an external strictification.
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
open DGSide Rebase

namespace Grading

variable {S T : Type u} [Ring S] [Algebra k S] [Ring T] [Algebra k T]
  (D : Grading k Q R) (E : Grading k T S)
  (φ : R ≃ₐ[k] S) (d : ℤ) (hd : 2 ≤ d)

abbrev stage := Cut.model D.model D.minimal (suspendedCutoff d hd)

theorem match_stage (z : D.ZeroPart) (w : E.ZeroPart)
    (u : D.Concentrated (2-d)) (v : E.Concentrated (2-d)) :
    Nonempty (Iso φ (D.stage d hd) (E.stage d hd)) := by
  let p := path φ u v
  obtain ⟨a,ha⟩ := COS.representative D.same E.same D.same_quasi E.same_quasi
    D.minimal E.minimal d hd p
  have e := (COS.representative_label φ D.same E.same D.same_quasi E.same_quasi
    D.minimal E.minimal d hd (D.coordinates z) (E.coordinates w) p a ha).mp
      (label φ u v (dgCutoff d hd))
  obtain ⟨g,hg,i,j⟩ := Coal.inverse_transition (a.common φ e) ha.1 ha.2.1
  exact ⟨⟨a.f,g.f,ha.1,hg,a.grade,g.grade,a.strict,g.strict,a.commute,g.amap,i,j,e⟩⟩

theorem no_full (i : ℤ) (van : D.W i = ⊥) (nz : ∃ x ∈ E.W i, x ≠ 0) :
    ¬ Nonempty (Iso φ D.model E.model) := by
  rintro ⟨F⟩
  let h := LinearEquiv.ofBijective _ (COS.top_bijective F (i-1))
  let v := ((D.weights i).symm.trans h).trans (E.weights i)
  obtain ⟨y,hy,ne⟩ := nz
  obtain ⟨x,hx⟩ := v.surjective ⟨y,hy⟩
  have z : x = 0 := by
    have hx' : x.val ∈ (⊥ : Submodule k Q) := (le_of_eq van) x.property
    rw [Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  rw [z,map_zero] at hx
  exact ne (congrArg Subtype.val hx.symm)

def Failure : Prop :=
  Nonempty (Iso φ (D.stage d hd) (E.stage d hd)) ∧
  ¬ Nonempty (Iso φ D.model E.model) ∧
  ∀ f : Arrow (D.stage d hd) (E.stage d hd),
    ¬ Extension φ D.minimal E.minimal (suspendedCutoff d hd) f

theorem failure (z : D.ZeroPart) (w : E.ZeroPart)
    (u : D.Concentrated (2-d)) (v : E.Concentrated (2-d))
    (i : ℤ) (van : D.W i = ⊥) (nz : ∃ x ∈ E.W i, x ≠ 0) :
    D.Failure E φ d hd := by
  have h := D.no_full E φ i van nz
  exact ⟨D.match_stage E φ d hd z w u v,h,fun _ e => h ⟨e.choose⟩⟩

end Grading

end HigherReconstruction.HHSharp
