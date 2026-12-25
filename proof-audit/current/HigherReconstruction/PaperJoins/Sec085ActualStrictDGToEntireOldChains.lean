import HigherReconstruction.PaperJoins.Sec085ActualRawHomMapFromHomogeneousDecomposition
import HigherReconstruction.PaperJoins.Sec085SeparateRawDisplaySameGenuineDGAndAllOriginalRoofs

/- Strictness on the *entire*, possibly inhomogeneous old dg Hom.
The source raw triangle predicate is needed precisely for
`actualTableStrictToFixedChainsWithRawLaw85`; its specific separate
display can avoid it while holding even the cohomological triangles fixed. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.PointRecovery.Morita
universe u v w
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 900000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {A : Chains k O} {D : Chains k U} {f : O → U}
  (g : A.table.StrictConeFunctor31 D.table f)

private theorem actualStrictTotalOnPairs85 {X Y Z : O} {i j : ℤ}
    (a : A.raw.space k X Y i) (b : A.raw.space k Y Z j) :
    actualStrictTableTotalHomMap85 g X Z (A.raw.mul a.val b.val) =
    D.raw.mul (actualStrictTableTotalHomMap85 g X Y a.val)
      (actualStrictTableTotalHomMap85 g Y Z b.val) := by
  calc
    _ = ((g.map X Z).app (i+j) (A.table.m (add_comm j i) b a)).val :=
      actualStrictTableTotalHomMapOnSummand85 g X Z (i+j) (A.table.m (add_comm j i) b a)
    _ = D.raw.mul ((g.map X Y).app i a).val ((g.map Y Z).app j b).val :=
      congrArg Subtype.val (g.comp (add_comm j i) b a)
    _ = _ := congrArg₂ (fun x y => D.raw.mul x y)
      (actualStrictTableTotalHomMapOnSummand85 g X Y i a).symm
      (actualStrictTableTotalHomMapOnSummand85 g Y Z j b).symm

theorem actualStrictTotalRawMultiplication85 {X Y Z : O}
    (a : A.raw.Hom X Y) (b : A.raw.Hom Y Z) :
    actualStrictTableTotalHomMap85 g X Z (A.raw.mul a b) =
    D.raw.mul (actualStrictTableTotalHomMap85 g X Y a)
      (actualStrictTableTotalHomMap85 g Y Z b) := by
  refine actualChainsFiniteHomogeneousInduction85 (A.raw.space k X Y) (A.internal X Y)
    (fun a => ∀ b : A.raw.Hom Y Z, actualStrictTableTotalHomMap85 g X Z (A.raw.mul a b) =
      D.raw.mul (actualStrictTableTotalHomMap85 g X Y a) (actualStrictTableTotalHomMap85 g Y Z b))
    ?_ ?_ ?_ a b
  · intro y
    simp only [A.raw.zero_mul,map_zero,D.raw.zero_mul]
  · intro i x y
    refine actualChainsFiniteHomogeneousInduction85 (A.raw.space k Y Z) (A.internal Y Z)
      (fun b => actualStrictTableTotalHomMap85 g X Z (A.raw.mul x.val b) =
        D.raw.mul (actualStrictTableTotalHomMap85 g X Y x.val) (actualStrictTableTotalHomMap85 g Y Z b))
      ?_ ?_ ?_ y
    · simp only [A.raw.mul_zero,map_zero,D.raw.mul_zero]
    · intro j z
      exact actualStrictTotalOnPairs85 g x z
    · intro s t hs ht
      simp only [A.raw.mul_add,map_add,hs,ht,D.raw.mul_add]
  · intro x y hx hy z
    simp only [A.raw.add_mul,map_add,hx,hy,D.raw.add_mul]

theorem actualStrictTotalRawDifferential85 {X Y : O} (a : A.raw.Hom X Y) :
    actualStrictTableTotalHomMap85 g X Y (A.d X Y a) =
      D.d (f X) (f Y) (actualStrictTableTotalHomMap85 g X Y a) := by
  refine actualChainsFiniteHomogeneousInduction85 (A.raw.space k X Y) (A.internal X Y)
    (fun a => actualStrictTableTotalHomMap85 g X Y (A.d X Y a) =
      D.d (f X) (f Y) (actualStrictTableTotalHomMap85 g X Y a)) ?_ ?_ ?_ a
  · simp only [map_zero]
  · intro n x
    calc
      _ = ((g.map X Y).app (n+1) ((A.table.hom X Y).d n x)).val :=
        actualStrictTableTotalHomMapOnSummand85 g X Y (n+1) ((A.table.hom X Y).d n x)
      _ = D.d (f X) (f Y) ((g.map X Y).app n x).val :=
        congrArg Subtype.val ((g.map X Y).comm n x).symm
      _ = _ := congrArg (D.d (f X) (f Y)) (actualStrictTableTotalHomMapOnSummand85 g X Y n x).symm
  · intro x y hx hy
    simp only [map_add, hx, hy]

def actualTableStrictToFixedChainsWithRawLaw85
    (tri : ∀ {X Y Z : O} {a : A.raw.Hom X Y} {b : A.raw.Hom Y Z} {c : A.raw.Hom Z X},
      A.raw.Triangle a b c →
      D.raw.Triangle (actualStrictTableTotalHomMap85 g X Y a)
        (actualStrictTableTotalHomMap85 g Y Z b) (actualStrictTableTotalHomMap85 g Z X c)) :
    Chains.Map A D f where
  raw := {
    map := (actualStrictTableTotalHomMap85 g _ _).toAddMonoidHom
    grade := by
      intro X Y n a ha
      let x : A.raw.space k X Y n := ⟨a,ha⟩
      change actualStrictTableTotalHomMap85 g X Y x.val ∈ D.raw.W (f X) (f Y) n
      rw [actualStrictTableTotalHomMapOnSummand85]
      exact ((g.map X Y).app n x).property
    one X := (actualStrictTableTotalHomMapOnSummand85 g X X 0 (A.table.id X)).trans
      (congrArg Subtype.val (g.unit X))
    mul a b := actualStrictTotalRawMultiplication85 g a b
    tri := tri }
  linear := by
    intro X Y r a
    exact map_smul (actualStrictTableTotalHomMap85 g X Y) r a
  chain a := actualStrictTotalRawDifferential85 g a

/-- A genuine old total Chains.Map from an auxiliary choice with no raw
triangle flags. No assumption whatsoever about the *target* raw flags,
the characteristic, graded Hom finiteness, cohomology, or input map. -/
def actualStrictDGTableLiftFromSeparateRawPresentation85 :
    Chains.Map A.withRawVacantTriangles85 D f :=
  actualTableStrictToFixedChainsWithRawLaw85 (A:=A.withRawVacantTriangles85) (D:=D) g
    (fun t => False.elim t.dist)

#print axioms actualStrictTotalRawMultiplication85
#print axioms actualStrictTotalRawDifferential85
#print axioms actualStrictDGTableLiftFromSeparateRawPresentation85
end HigherReconstruction.Periodic.Cat
end