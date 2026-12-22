import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTriple
import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairSwap

/-! The genuine cyclic comparison on the whole left-reduced triple.
Its first pair lifts the native ordinary cyclic first pair using the
same reduced right vertex. Its second pair is the same reduced swap.
In particular its ordinary projection is the actual original rotation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

local instance nativeSameFReducedRotatePairLeftOpen (i j : Fin (nativeSameFFiniteAffineSize X)) :
    IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_left f i j) :=
  nativeSameFOriginalLeftReducedClosedFibrePair_left_open f i j

private def nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirstOrdinary :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      newPair (nativeSameFOriginalClosedFibreAtlasData f) b c :=
  (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
    newTripleRotate (nativeSameFOriginalClosedFibreAtlasData f) a b c) ≫
    pullback.fst (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) b c)
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) b a)

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst_square :
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b) ≫
        nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b =
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirstOrdinary f a b c ≫
      newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) b c := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let m := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c
  let post := nativeSameFOriginalLeftReducedClosedFibrePair_right f a b
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b
  let p := newPairRight D a b
  let s := newTripleRotate D a b c
  let v := pullback.fst (newPairLeft D b c) (newPairLeft D b a)
  let l := newPairLeft D b c
  have hr : post ≫ r = q ≫ p := nativeSameFOriginalLeftReducedClosedFibrePair_right_toOrdinary f a b
  have hm : m ≫ newTripleOne D a b c = (u ≫ q) ≫ p :=
    nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_one f a b c
  have hs : s ≫ newTripleZero D b c a = newTripleOne D a b c := newTripleRotate_zero D a b c
  change (u ≫ post) ≫ r = ((m ≫ s) ≫ v) ≫ l
  calc
    _ = (u ≫ q) ≫ p := by rw [Category.assoc, hr, ← Category.assoc]
    _ = m ≫ newTripleOne D a b c := hm.symm
    _ = m ≫ (s ≫ newTripleZero D b c a) := congrArg (fun k => m ≫ k) hs.symm
    _ = _ := by
      change m ≫ (s ≫ (v ≫ l)) = ((m ≫ s) ≫ v) ≫ l
      simp only [Category.assoc]

private def nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f b c :=
  pullback.lift
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b)
    (nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirstOrdinary f a b c)
    (nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst_square f a b c)

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst_left :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f b c =
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b :=
  pullback.lift_fst _ _ _

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f b c =
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirstOrdinary f a b c :=
  pullback.lift_snd _ _ _

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotateSecond_left :
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b) ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b a =
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b := by
  rw [Category.assoc, nativeSameFOriginalLeftReducedClosedFibrePair_swap_left f a b]

def nativeSameFOriginalLeftReducedClosedFibreTriple_rotate :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalLeftReducedClosedFibreTriple f b c a :=
  pullback.lift (nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst f a b c)
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b)
    ((nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst_left f a b c).trans
      (nativeSameFOriginalLeftReducedClosedFibreTriple_rotateSecond_left f a b c).symm)

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fst :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a =
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst f a b c :=
  pullback.lift_fst _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fac :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a =
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b :=
  pullback.lift_snd _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f b c a =
    nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
      newTripleRotate (nativeSameFOriginalClosedFibreAtlasData f) a b c := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let z := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let m := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c
  let m' := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f b c a
  let s := newTripleRotate D a b c
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let u' := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a
  let v' := nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a
  let p := pullback.fst (newPairLeft D a b) (newPairLeft D a c)
  let p' := pullback.fst (newPairLeft D b c) (newPairLeft D b a)
  let q' := pullback.snd (newPairLeft D b c) (newPairLeft D b a)
  let g := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let g₀ := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f b c
  let g₁ := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f b a
  let A := nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst f a b c
  let S := nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b
  let S₀ := newPairSwap D a b
  have h₀ : m' ≫ p' = u' ≫ g₀ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst f b c a
  have h₁ : m' ≫ q' = v' ≫ g₁ := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_snd f b c a
  have hp : m ≫ p = u ≫ g := nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst f a b c
  have hz₀ : z ≫ u' = A := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fst f a b c
  have hz₁ : z ≫ v' = u ≫ S := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fac f a b c
  have hA : A ≫ g₀ = (m ≫ s) ≫ p' :=
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotateFirst_toOrdinary f a b c
  have hS : S ≫ g₁ = g ≫ S₀ := nativeSameFOriginalLeftReducedClosedFibrePair_swap_toOrdinary f a b
  have hs : s ≫ q' = p ≫ S₀ := newTripleRotate_fac D a b c
  change z ≫ m' = m ≫ s
  apply pullback.hom_ext
  · change (z ≫ m') ≫ p' = (m ≫ s) ≫ p'
    calc
      _ = (z ≫ u') ≫ g₀ := by rw [Category.assoc, h₀, ← Category.assoc]
      _ = A ≫ g₀ := by rw [hz₀]
      _ = _ := hA
  · change (z ≫ m') ≫ q' = (m ≫ s) ≫ q'
    calc
      _ = (z ≫ v') ≫ g₁ := by rw [Category.assoc, h₁, ← Category.assoc]
      _ = (u ≫ S) ≫ g₁ := by rw [hz₁]
      _ = (u ≫ g) ≫ S₀ := by rw [Category.assoc, hS, ← Category.assoc]
      _ = (m ≫ p) ≫ S₀ := by rw [hp]
      _ = _ := by
        symm
        rw [Category.assoc, hs, ← Category.assoc]

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fac
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_toOrdinary
end HigherReconstruction.D5ActualAffine
end
