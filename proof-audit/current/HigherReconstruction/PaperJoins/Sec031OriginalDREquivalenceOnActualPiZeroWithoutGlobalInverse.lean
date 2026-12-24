import HigherReconstruction.OddRoofDRRecognition

/-! DR 2.2 as actually needed by the contact consequence: the induced
map on the connected components of the genuine MC simplicial sets.
An explicit simplicial homotopy inverse is NOT needed.  The independent
recognition of actual zero/one simplices and the exact prescribed
vertex map are still required, as in OddRoofDRRecognition. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

/-- These components belong to the actual simplicial set, not the
formal path relation of a chosen comparison or the contact relation. -/
def actualArcSketch31 (X : SetData) : Sketch := ⟨X.obj 0, X.Arc⟩

def actualArcSetoid31 (X : SetData) : Setoid (X.obj 0) where
  r := (actualArcSketch31 X).Linked
  iseqv := ⟨fun x => .refl x, fun h => .symm _ _ h, fun h e => .trans _ _ _ h e⟩

def actualSimplicialComponents31 {X Y : SetData} (f : Map X Y) :
    Quotient (actualArcSetoid31 X) → Quotient (actualArcSetoid31 Y) :=
  Quotient.map (f.app 0) (fun _ _ h =>
    Sketch.carry (X:=actualArcSketch31 X) (Y:=actualArcSketch31 Y)
      (fun _ _ a => f.arc a) h)

/-- Recognition transports components in both directions without
claiming that a DR weak equivalence supplies a strict inverse on cochains. -/
private theorem actualModelLinked31 {S : Sketch} {X : SetData} (a : Model S X)
    (x y : S.V) :
    S.Linked x y ↔ (actualArcSketch31 X).Linked (a.pts x) (a.pts y) := by
  let fw : Sketch.Covers (X:=S) (Y:=actualArcSketch31 X) a.pts :=
    fun u v c => a.lines u v c
  let bw : Sketch.Covers (X:=actualArcSketch31 X) (Y:=S) a.pts.symm := by
    intro u v c
    exact (a.lines _ _).symm (by simpa only [Equiv.apply_symm_apply] using c)
  constructor
  · exact Sketch.carry fw
  · intro h
    simpa only [Equiv.symm_apply_apply] using Sketch.carry bw h

private def actualModelComponentEquiv31 {S : Sketch} {X : SetData} (a : Model S X)
    (A : Setoid S.V) (hA : ∀ x y, A.r x y ↔ S.Linked x y) :
    Quotient A ≃ Quotient (actualArcSetoid31 X) where
  toFun := Quotient.map a.pts (fun x y h =>
    (actualModelLinked31 a x y).mp ((hA x y).mp h))
  invFun := Quotient.map a.pts.symm (fun x y h =>
    (hA _ _).mpr ((actualModelLinked31 a _ _).mpr
      (by simpa only [Equiv.apply_symm_apply] using h)))
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro v
    change Quotient.mk A (a.pts.symm (a.pts v)) = Quotient.mk A v
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro v
    change Quotient.mk (actualArcSetoid31 X) (a.pts (a.pts.symm v)) =
      Quotient.mk (actualArcSetoid31 X) v
    rw [Equiv.apply_symm_apply]

/-- Exact particular MC simplicial map with the prescribed action on
the very vertices of the original theorem.  Only the pi-zero part of
the published DR theorem is an input, not a fabricated local quotient
comparison and not a chosen global homotopy inverse. -/
structure ActualComponentWitness31 {S T : Sketch} (g : S.V → T.V) where
  domain : SetData
  range : SetData
  source : Model S domain
  target : Model T range
  arrow : Map domain range
  pi0 : Function.Bijective (actualSimplicialComponents31 arrow)
  vertex : ∀ x, target.pts (g x) = arrow.app 0 (source.pts x)

namespace ActualComponentWitness31
variable {S T : Sketch} {g : S.V → T.V} (w : ActualComponentWitness31 g)

include w in
theorem reflect31 {x y : S.V} (h : T.Linked (g x) (g y)) : S.Linked x y := by
  have h' := (actualModelLinked31 w.target _ _).mp h
  have eq : actualSimplicialComponents31 w.arrow
      (Quotient.mk (actualArcSetoid31 w.domain) (w.source.pts x)) =
      actualSimplicialComponents31 w.arrow
      (Quotient.mk (actualArcSetoid31 w.domain) (w.source.pts y)) := by
    change Quotient.mk (actualArcSetoid31 w.range) (w.arrow.app 0 (w.source.pts x)) =
      Quotient.mk (actualArcSetoid31 w.range) (w.arrow.app 0 (w.source.pts y))
    rw [← w.vertex x,← w.vertex y]
    exact Quotient.sound h'
  exact (actualModelLinked31 w.source _ _).mpr (Quotient.exact (w.pi0.1 eq))

include w in
theorem classes31 (A : Setoid S.V) (B : Setoid T.V)
    (ha : ∀ x y, A.r x y ↔ S.Linked x y)
    (hb : ∀ x y, B.r x y ↔ T.Linked x y) :
    ∃ E : Quotient A ≃ Quotient B, ∀ x, E (Quotient.mk A x) = Quotient.mk B (g x) := by
  let F := actualModelComponentEquiv31 w.source A ha
  let G := actualModelComponentEquiv31 w.target B hb
  let K := Equiv.ofBijective (actualSimplicialComponents31 w.arrow) w.pi0
  refine ⟨(F.trans K).trans G.symm,?_⟩
  intro x
  apply G.injective
  change G (G.symm (K (F (Quotient.mk A x)))) = G (Quotient.mk B (g x))
  rw [Equiv.apply_symm_apply]
  change Quotient.mk (actualArcSetoid31 w.range) (w.arrow.app 0 (w.source.pts x)) =
    Quotient.mk (actualArcSetoid31 w.range) (w.target.pts (g x))
  rw [w.vertex x]

end ActualComponentWitness31

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

/-- Named external statement: the particular recognized actual DR maps
have bijective connected components. Unlike Equivalences, this does
not request data of a simplicial homotopy inverse. -/
def ActualDRPiZero31 (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] : Prop :=
  ∀ {S T : Sketch} {g : S.V → T.V}, InstanceOf k I S T g →
    Nonempty (ActualComponentWitness31 g)

theorem consumeActualDRPiZero31 (dr : ActualDRPiZero31 k I) :
    DRComponentInput k I ∧ ∀ (P : Palette k I) (o : Weight.Labels I) (W : ℕ), DR22 P o W := by
  constructor
  · intro P a b M R D x y hx hy h
    obtain ⟨e⟩ := dr (InstanceOf.linear P a b M R D (fun r _ => strict_quasi (D.linear r)))
    let u : Vert P a M := ⟨x,hx⟩
    let v : Vert P a M := ⟨y,hy⟩
    exact (arrays_iff u v).mpr (e.reflect31 ((arrays_iff (straight D u) (straight D v)).mp h))
  · intro P o W s t T g qT
    obtain ⟨hs,h⟩ := (dg_iff T o).mpr g
    obtain ⟨e⟩ := dr (InstanceOf.taylor P o W s t T hs h (of_quasi T qT))
    obtain ⟨D,eq⟩ := e.classes31 (sourceEq o W k) (targetEq P W) weighted_iff target_iff
    exact ⟨D,fun x _ => eq x⟩

/- No choice of a simplicial inverse is required in consumeActualDRPiZero31. -/
#print axioms actualModelLinked31
#print axioms ActualComponentWitness31.reflect31
#print axioms ActualComponentWitness31.classes31
#print axioms consumeActualDRPiZero31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
end
