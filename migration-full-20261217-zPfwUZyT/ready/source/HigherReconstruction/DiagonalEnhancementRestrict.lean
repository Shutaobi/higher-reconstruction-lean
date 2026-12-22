import HigherReconstruction.DiagonalEnhancementCone
import HigherReconstruction.DiagonalEnhancementRoute
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}

namespace Route
variable {C D E : Category.{u,v,w} k}

/-- Restrict the equivalence to *any* family of objects and any
compatible choices of images. Objectwise H⁰-isomorphisms are enough:
strictification is the preceding family of dg cone comparisons. -/
theorem restrict (r : Route C D) (x : J → C.Obj) (y : J → D.Obj)
    (h : ∀ i, r.carries (x i) (y i)) : (C.dg.full x).Path (D.dg.full y) := by
  induction r with
  | @forward C D F =>
    have a := F.toEmbedding.path x
    have m : ∀ i, Nonempty (D.dg.Match ((F.obj ∘ x) i) (y i)) := h
    exact a.trans (Table.Stitch.path (fun i => (m i).some))
  | symm _ ih => exact (ih y x h).symm
  | @trans C D E F G ih jh =>
    have q : ∀ i, ∃ z, F.carries (x i) z ∧ G.carries z (y i) := h
    choose z hx hy using q
    exact (ih x z hx).trans (jh z y hy)

theorem transport (r : Route C D) (x : J → C.Obj) :
    ∃ y : J → D.Obj, (C.dg.full x).Path (D.dg.full y) := by
  choose y hy using fun i => r.total.1 (x i)
  exact ⟨y,r.restrict x y hy⟩

theorem named (r : Route C D) {x₁ : C.Obj} {y₁ : D.Obj} (h : r.carries x₁ y₁)
    (x₀ : C.Obj) :
    ∃ y₀ : D.Obj, (C.dg.full (fun i : Bool => if i then x₁ else x₀)).Path
      (D.dg.full (fun i : Bool => if i then y₁ else y₀)) := by
  obtain ⟨y₀,h₀⟩ := r.total.1 x₀
  refine ⟨y₀,r.restrict _ _ ?_⟩
  rintro (_|_)
  · exact h₀
  · exact h

#print axioms restrict
#print axioms transport
#print axioms named
end Route
end HigherReconstruction.PointRecovery.Morita
end
