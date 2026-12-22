import HigherReconstruction.DiagonalSection31CFOriginalARRTWShapeNeighborhood31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCornerClosureAssembly31

/-! In a given chart use the same strict raw reinsertions, positivity
of the common prefix and affine normalization. They identify the
actual normalized tail factors with the literal open ellipsoid tuple.
Density then installs the continuous closure map, before choosing
any angle, primitive or orientation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators
variable {b n : ℕ}

abbrev CF31ARRTWOriginalRelative31 (C : Finset (Slot b n)) (O : Set (Chart ℝ b n)) :=
  ↥(O ∩ cf31A8CornerSector C : Set (Chart ℝ b n))

abbrev CF31ARRTWOriginalStrict31 (C : Finset (Slot b n)) (O : Set (Chart ℝ b n)) :=
  {y : CF31ARRTWOriginalRelative31 C O // y.val ∈ cf31A8CornerStrict C}

def cf31ARRTWOriginalStrictRestrict31
    (C : Finset (Slot b n)) {O N : Set (Chart ℝ b n)} (h : O ⊆ N)
    (y : CF31ARRTWOriginalStrict31 C O) : CF31ARRTWOriginalStrict31 C N :=
  ⟨⟨y.val.val,h y.val.property.1,y.val.property.2⟩,y.property⟩

private theorem cf31ARRTWOriginalTailShapeEllipsoid_exists31
    (Z : CF31ARRTWOriginalTails31 b n) (S : CF31ARRTWRetainedSubset31 b n) (y : Chart ℝ b n)
    (h : 0 < cf31ARRTWClusterRadius31 S.val (fun j => cf31ARRTWGraftTailValue31 (Z S j) y)) :
    ∃ w : CF31ARRTWEllipsoid (↥S.val), w.val = fun i => cf31ARRTWOriginalTailShape31 Z S i y := by
  have hn : S.val.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
  let p (i : CFDoubleLabels31 b n) := cf31ARRTWGraftTailValue31 (Z S i) y
  let v := cf31ARRTWClusterShape31 S.val p
  have hm := cf31ARRTWClusterShape_moments31 S.val hn p h
  refine ⟨⟨fun i => v i.val,?_,?_,?_⟩,rfl⟩
  · change (∑ i ∈ S.val.attach, (v i.val).1) = 0
    exact (Finset.sum_attach S.val (fun i => (v i.val).1)).trans hm.1
  · change (∑ i ∈ S.val.attach, (v i.val).2) = 0
    exact (Finset.sum_attach S.val (fun i => (v i.val).2)).trans hm.2.1
  · change (∑ i ∈ S.val.attach, ((v i.val).1^2+(v i.val).2^2)) = 1
    exact (Finset.sum_attach S.val (fun i => (v i.val).1^2+(v i.val).2^2)).trans hm.2.2

structure CF31ARRTWOriginalGraftIngress31 (C : Finset (Slot b n)) (N : Set (Chart ℝ b n))
    (Z : CF31ARRTWOriginalTails31 b n) where
  U : CF31ARRTWOriginalStrict31 C N → CFConfPlus31 ℝ b n
  common : CF31ARRTWRetainedSubset31 b n → Chart ℝ b n → List CF31MagnifyingStep
  pos : ∀ (y : CF31ARRTWOriginalStrict31 C N) (S : CF31ARRTWRetainedSubset31 b n),
    ∀ a ∈ common S y.val.val, 0 < a.2
  read : ∀ (y : CF31ARRTWOriginalStrict31 C N) (S : CF31ARRTWRetainedSubset31 b n)
    (i : ↥S.val), cf31DoubleOpenPoint (U y) i.val =
      cf31GraftPath (common S y.val.val ++
        (Z S i.val).map (fun a => (a.1 y.val.val,a.2 y.val.val))) 0

structure CF31ARRTWOriginalGraftClosure31 {k : WithTop ℕ∞} {C : Finset (Slot b n)}
    {N : Set (Chart ℝ b n)} {y₀ : Chart ℝ b n} {Z : CF31ARRTWOriginalTails31 b n}
    (F : CF31ARRTWOriginalShapeNeighborhood31 k N y₀ Z)
    (I : CF31ARRTWOriginalGraftIngress31 C N Z) where
  κ : CF31ARRTWOriginalRelative31 C F.O → cf31ARRTWOpenEllipsoidClosure31 b n
  continuous_κ : Continuous κ
  shape_read : ∀ (y : CF31ARRTWOriginalRelative31 C F.O)
    (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val),
    ((κ y).val S).val i = cf31ARRTWOriginalTailShape31 Z S i y.val
  open_read : ∀ y : CF31ARRTWOriginalStrict31 C F.O,
    (κ y.val).val = cf31ARRTWOpenEllipsoid31 (I.U (cf31ARRTWOriginalStrictRestrict31 C F.subset_N y))

private theorem cf31ARRTWOriginalTailShape_open31
    {C : Finset (Slot b n)} {N : Set (Chart ℝ b n)} {Z : CF31ARRTWOriginalTails31 b n}
    (I : CF31ARRTWOriginalGraftIngress31 C N Z) (y : CF31ARRTWOriginalStrict31 C N)
    (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
    cf31ARRTWOriginalTailShape31 Z S i y.val.val = (cf31ARRTWOpenEllipsoid31 (I.U y) S).val i :=
  (cf31ARRTWOpenEllipsoid_ofGraftPrefix31 (I.U y) S (I.common S y.val.val) (I.pos y S)
    (fun j => (Z S j).map (fun a => (a.1 y.val.val,a.2 y.val.val)))
    (fun j hj => I.read y S ⟨j,hj⟩) i).symm

theorem cf31ARRTWOriginalGraftClosure_exists31
    {k : WithTop ℕ∞} {C : Finset (Slot b n)} {N : Set (Chart ℝ b n)} {y₀ : Chart ℝ b n}
    {Z : CF31ARRTWOriginalTails31 b n}
    (F : CF31ARRTWOriginalShapeNeighborhood31 k N y₀ Z)
    (I : CF31ARRTWOriginalGraftIngress31 C N Z) :
    Nonempty (CF31ARRTWOriginalGraftClosure31 F I) := by
  let E := CF31ARRTWOriginalRelative31 C F.O
  have hP (y : E) (S : CF31ARRTWRetainedSubset31 b n) :=
    cf31ARRTWOriginalTailShapeEllipsoid_exists31 Z S y.val (F.radius_pos S y.val y.property.1)
  let P : E → CF31ARRTWEllipsoidProduct31 b n := fun y S => Classical.choose (hP y S)
  have hRead (y : E) (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      (P y S).val i = cf31ARRTWOriginalTailShape31 Z S i y.val :=
    congrFun (Classical.choose_spec (hP y S)) i
  have hcontinuous (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      Continuous (fun y : E => (P y S).val i) := by
    simp only [hRead]
    exact continuousOn_iff_continuous_restrict.mp
      ((F.shape_smooth S i).continuousOn.mono Set.inter_subset_left)
  let U (y : CF31ARRTWOriginalStrict31 C F.O) : CFConfPlus31 ℝ b n :=
    I.U (cf31ARRTWOriginalStrictRestrict31 C F.subset_N y)
  have hopen (y : E) (hy : y.val ∈ cf31A8CornerStrict C)
      (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      (P y S).val i = (cf31ARRTWOpenEllipsoid31 (U ⟨y,hy⟩) S).val i :=
    (hRead y S i).trans (cf31ARRTWOriginalTailShape_open31 I
      (cf31ARRTWOriginalStrictRestrict31 C F.subset_N ⟨y,hy⟩) S i)
  obtain ⟨κ,hκ,hκP⟩ := cf31ARRTW_originalCornerClosure31 C F.O F.isOpen_O P hcontinuous U hopen
  refine ⟨⟨κ,hκ,?_,?_⟩⟩
  · intro y S i
    rw [hκP y]
    exact hRead y S i
  · intro y
    rw [hκP y.val]
    funext S
    apply Subtype.ext
    funext i
    exact hopen y.val y.property S i

#print axioms cf31ARRTWOriginalGraftClosure_exists31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
