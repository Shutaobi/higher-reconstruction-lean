import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTripleRotate

/-! Before passing to the glued reduced fibre, both original projections
of the cyclic correction have the same read in its literal left vertex.
This uses only the actual target pullback, the actual second projection
of the lift, and the actual original swap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

local instance nativeSameFReducedTripleVertexPairOpen (i j : Fin (nativeSameFFiniteAffineSize X)) :
    IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_left f i j) :=
  nativeSameFOriginalLeftReducedClosedFibrePair_left_open f i j

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_vertexCondition :
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f a b =
    nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f a c :=
  pullback.condition

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_snd :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b a) =
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b := by
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let v := nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let s := nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f b a
  let r := nativeSameFOriginalLeftReducedClosedFibrePair_right f a b
  have ht : t ≫ v = u ≫ s :=
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fac f a b c
  have hs : s ≫ l = r := nativeSameFOriginalLeftReducedClosedFibrePair_swap_left f a b
  change t ≫ (v ≫ l) = u ≫ r
  calc
    _ = (t ≫ v) ≫ l := (Category.assoc t v l).symm
    _ = (u ≫ s) ≫ l := congrArg (fun k => k ≫ l) ht
    _ = u ≫ (s ≫ l) := Category.assoc u s l
    _ = u ≫ r := congrArg (fun k => u ≫ k) hs

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_fst :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b c) =
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b := by
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  have h := nativeSameFOriginalLeftReducedClosedFibreTriple_vertexCondition f b c a
  exact (congrArg (fun k => t ≫ k) h).trans
    (nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_snd f a b c)

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_vertexCondition
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_snd
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_fst
end HigherReconstruction.D5ActualAffine
end
