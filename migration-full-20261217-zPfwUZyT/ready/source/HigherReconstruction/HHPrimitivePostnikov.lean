import HigherReconstruction.HHPrimitiveFromDG
import HigherReconstruction.HHPrimitiveCohomHead
import HigherReconstruction.HHPrimitiveRadSum

/-!
# §4: all three finite Postnikov criteria

The index q is the suspended degree −d. The layer H^(1−d) really is
Cohom P (q+1), not an independently specified bimodule. The fixed pair
is over the common H⁰ algebra R, i.e. after transporting H⁰ by φ.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


open Cut
variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))


variable (bound : ∀ i j, -q < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L' i j))

variable (roots : Block.RootCondition k)
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))


def SameMatrix (L : Resolutions P) (L' : Resolutions P') (d : ℤ) : Prop :=
  ∀ i, Module.finrank k (pairLinear L' i d) = Module.finrank k (pairLinear L i d)

set_option maxHeartbeats 1100000 in
include deep fg fg' bound bound' in
theorem matrix_of_head [IsNoetherianRing R] (x : Frame M N q)
    (heads : SameHead (HHSemi.presents_minimal P t (minUnary m) qi coords)
      (HHSemi.presents_minimal P' t' (minUnary n) qi' coords') (q+1)) :
    SameMatrix L L' (-q) :=
  fun i => matrix_of_cohomHead L L' t t' qi qi' m n deep coords coords' fg fg' x heads i
    (bound i _ (by omega)) (bound' i _ (by omega))

set_option maxHeartbeats 1300000 in
include qi qi' m n deep coords coords' fg fg' roots bound bound' hI residue in
theorem finite_postnikov (x : Frame M N q) :
    let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
    let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
    (ExtendsPair x ↔ SameMatrix L L' (-q)) ∧
    (SameMatrix L L' (-q) ↔ SameHead hP hP' (q+1)) ∧
    (SameHead hP hP' (q+1) ↔ ExtendsPair x) ∧
    (SameLayer hP hP' (q+1) ↔ ExtendsPair x) := by
  intro hP hP'
  letI := IsNoetherianRing.of_finite Z R
  have ie : ExtendsPair x ↔ SameMatrix L L' (-q) :=
    extends_iff_matrix L L' t t' qi qi' m n deep coords coords' fg fg' bound bound' roots I hI residue x
  have il : ExtendsPair x → SameLayer hP hP' (q+1) :=
    cohom_of_extension t t' qi qi' m n deep coords coords' x
  have he : SameHead hP hP' (q+1) → SameMatrix L L' (-q) :=
    matrix_of_head L L' t t' qi qi' m n deep coords coords' fg fg' bound bound' x
  have eh : SameMatrix L L' (-q) ↔ SameHead hP hP' (q+1) :=
    ⟨fun h => (il (ie.mpr h)).head,he⟩
  exact ⟨ie,eh,(ie.trans eh).symm,⟨fun h => ie.mpr (he h.head),il⟩⟩

#print axioms matrix_of_head
#print axioms finite_postnikov
end HigherReconstruction.HHPrimitive

