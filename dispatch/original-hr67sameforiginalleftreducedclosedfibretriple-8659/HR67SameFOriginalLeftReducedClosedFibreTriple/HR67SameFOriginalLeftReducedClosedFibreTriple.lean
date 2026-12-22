import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePair
import HROriginalKMNativeBaseChangeAtlasTriple

/-! The actual three-fold comparison uses the two original left-reduced
pairs over the same left reduced vertex. Its ordinary projection lands
in the already glued native ordinary triple, not in another model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

local instance nativeSameFLeftReducedTriplePairOpen (i j : Fin (nativeSameFFiniteAffineSize X)) :
    IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_left f i j) :=
  nativeSameFOriginalLeftReducedClosedFibrePair_left_open f i j

abbrev nativeSameFOriginalLeftReducedClosedFibreTriple : Scheme.{u} :=
  pullback (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_left f a c)

abbrev nativeSameFOriginalLeftReducedClosedFibreTriple_fst :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f a b :=
  pullback.fst (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_left f a c)

abbrev nativeSameFOriginalLeftReducedClosedFibreTriple_snd :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f a c :=
  pullback.snd (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_left f a c)

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_condition :
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b) ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b =
    (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c) ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let v := nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let l' := nativeSameFOriginalLeftReducedClosedFibrePair_left f a c
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let q' := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a
  let p := newPairLeft D a b
  let p' := newPairLeft D a c
  have h : l ≫ r = q ≫ p := (nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a b).w
  have h' : l' ≫ r = q' ≫ p' := (nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a c).w
  have hred : u ≫ l = v ≫ l' := pullback.condition
  calc
    (u ≫ q) ≫ p = (u ≫ l) ≫ r := by rw [Category.assoc, ← h, ← Category.assoc]
    _ = (v ≫ l') ≫ r := congrArg (fun k => k ≫ r) hred
    _ = (v ≫ q') ≫ p' := by
      symm
      rw [Category.assoc, ← h', ← Category.assoc]

def nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
      newTriple (nativeSameFOriginalClosedFibreAtlasData f) a b c :=
  pullback.lift
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b)
    (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c)
    (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_condition f a b c)

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst :
    nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
      pullback.fst (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
        (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
    nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b :=
  pullback.lift_fst _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_snd :
    nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
      pullback.snd (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
        (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
    nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c :=
  pullback.lift_snd _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_one :
    nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
      newTripleOne (nativeSameFOriginalClosedFibreAtlasData f) a b c =
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b) ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b := by
  rw [newTripleOne, ← Category.assoc, nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst f a b c]

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_two :
    nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c ≫
      newTripleTwo (nativeSameFOriginalClosedFibreAtlasData f) a b c =
    (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a c) ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a c := by
  rw [newTripleTwo, ← Category.assoc, nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_snd f a b c]

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_fst
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_snd
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_one
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary_two
end HigherReconstruction.D5ActualAffine
end
