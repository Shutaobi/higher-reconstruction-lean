import HigherReconstruction.HR67SameFFiniteStructureCechSheafPairFaces

/-! The first signed sheaf restriction on one original ordered pair.
The two input sheaves are the original singleton direct images; the
output is the actual pair-intersection direct image. Deleting the
smaller index restricts the second component with sign +1. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X]
  (a b : Fin (nativeSameFFiniteAffineSize X)) (hab : a < b)

def nativeSameFFiniteStructureCechSheafOrderedPair :
    Intersection (nativeSameFFiniteAffineSize X) 1 :=
  ⟨{a,b}, Finset.card_pair hab.ne⟩

def nativeSameFFiniteStructureCechSheafPairFirst :
    Face (nativeSameFFiniteStructureCechSheafOrderedPair X a b hab).val :=
  ⟨a, by change a ∈ ({a,b} : Finset (Fin (nativeSameFFiniteAffineSize X))); simp⟩

def nativeSameFFiniteStructureCechSheafPairSecond :
    Face (nativeSameFFiniteStructureCechSheafOrderedPair X a b hab).val :=
  ⟨b, by change b ∈ ({a,b} : Finset (Fin (nativeSameFFiniteAffineSize X))); simp⟩

theorem nativeSameFFiniteStructureCechSheafPair_signs :
    let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
    let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
    let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
    sign q.val i.val = 1 ∧ sign q.val j.val = -1 := by
  have hba : ¬ b < a := not_lt_of_ge hab.le
  have single : insert a (∅ : Finset (Fin (nativeSameFFiniteAffineSize X))) = {a} := by
    ext i
    simp
  refine ⟨?_, ?_⟩
  · change (-1 : ℤ) ^ (({a,b} : Finset (Fin (nativeSameFFiniteAffineSize X))).filter
      (fun t => t < a)).card = 1
    simp only [Finset.filter_insert, Finset.filter_singleton, lt_irrefl, hba, if_false,
      Finset.card_empty, pow_zero]
  · change (-1 : ℤ) ^ (({a,b} : Finset (Fin (nativeSameFFiniteAffineSize X))).filter
      (fun t => t < b)).card = -1
    simp only [Finset.filter_insert, Finset.filter_singleton, hab, lt_irrefl, if_true, if_false,
      single, Finset.card_singleton, pow_one]

def nativeSameFFiniteStructureCechSheafPairZeros : X.Modules :=
  let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
  let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
  let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
  Limits.prod (nativeSameFFiniteStructureCechSheafZeroTerm X (face q j))
    (nativeSameFFiniteStructureCechSheafZeroTerm X (face q i))

def nativeSameFFiniteStructureCechSheafPairAugment :
    nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafPairZeros X a b hab :=
  let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
  let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
  let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
  Limits.prod.lift (nativeSameFFiniteStructureCechSheafAugmentComponent X (face q j))
    (nativeSameFFiniteStructureCechSheafAugmentComponent X (face q i))

def nativeSameFFiniteStructureCechSheafPairDeltaZero :
    nativeSameFFiniteStructureCechSheafPairZeros X a b hab ⟶
      nativeSameFFiniteStructureCechSheafPairTerm X (nativeSameFFiniteStructureCechSheafOrderedPair X a b hab) :=
  let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
  let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
  let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
  (Limits.prod.snd ≫ nativeSameFFiniteStructureCechSheafFace X q i) -
    (Limits.prod.fst ≫ nativeSameFFiniteStructureCechSheafFace X q j)

theorem nativeSameFFiniteStructureCechSheafPairDeltaZero_signed :
    let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
    let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
    let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
    let P := nativeSameFFiniteStructureCechSheafPairZeros X a b hab
    let p₂ : P ⟶ nativeSameFFiniteStructureCechSheafZeroTerm X (face q i) := Limits.prod.snd
    let p₁ : P ⟶ nativeSameFFiniteStructureCechSheafZeroTerm X (face q j) := Limits.prod.fst
    nativeSameFFiniteStructureCechSheafPairDeltaZero X a b hab =
      sign q.val i.val • (p₂ ≫ nativeSameFFiniteStructureCechSheafFace X q i) +
        sign q.val j.val • (p₁ ≫ nativeSameFFiniteStructureCechSheafFace X q j) := by
  let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
  let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
  let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
  let P := nativeSameFFiniteStructureCechSheafPairZeros X a b hab
  let u : P ⟶ nativeSameFFiniteStructureCechSheafPairTerm X q :=
    Limits.prod.snd ≫ nativeSameFFiniteStructureCechSheafFace X q i
  let v : P ⟶ nativeSameFFiniteStructureCechSheafPairTerm X q :=
    Limits.prod.fst ≫ nativeSameFFiniteStructureCechSheafFace X q j
  have hs : sign q.val i.val = 1 ∧ sign q.val j.val = -1 :=
    nativeSameFFiniteStructureCechSheafPair_signs X a b hab
  change u - v = sign q.val i.val • u + sign q.val j.val • v
  rw [hs.1, hs.2]
  simp only [one_zsmul, neg_zsmul, sub_eq_add_neg]

theorem nativeSameFFiniteStructureCechSheafPairDeltaZero_read
    (W : X.Opens) (x : chartSections W (nativeSameFFiniteStructureCechSheafPairZeros X a b hab)) :
    let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
    let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
    let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
    let P := nativeSameFFiniteStructureCechSheafPairZeros X a b hab
    let p₂ : P ⟶ nativeSameFFiniteStructureCechSheafZeroTerm X (face q i) := Limits.prod.snd
    let p₁ : P ⟶ nativeSameFFiniteStructureCechSheafZeroTerm X (face q j) := Limits.prod.fst
    ((nativeSameFFiniteStructureCechSheafPairDeltaZero X a b hab).val.app (op W)).hom x =
      ((nativeSameFFiniteStructureCechSheafFace X q i).val.app (op W)).hom ((p₂.val.app (op W)).hom x) -
        ((nativeSameFFiniteStructureCechSheafFace X q j).val.app (op W)).hom ((p₁.val.app (op W)).hom x) :=
  rfl

theorem nativeSameFFiniteStructureCechSheafPairDeltaZero_augment :
    nativeSameFFiniteStructureCechSheafPairAugment X a b hab ≫
      nativeSameFFiniteStructureCechSheafPairDeltaZero X a b hab = 0 := by
  let q := nativeSameFFiniteStructureCechSheafOrderedPair X a b hab
  let i := nativeSameFFiniteStructureCechSheafPairFirst X a b hab
  let j := nativeSameFFiniteStructureCechSheafPairSecond X a b hab
  let ei := nativeSameFFiniteStructureCechSheafAugmentComponent X (face q i)
  let ej := nativeSameFFiniteStructureCechSheafAugmentComponent X (face q j)
  let di := nativeSameFFiniteStructureCechSheafFace X q i
  let dj := nativeSameFFiniteStructureCechSheafFace X q j
  let z := nativeSameFFiniteStructureCechSheafPairUnit X q
  have hi : ei ≫ di = z := nativeSameFFiniteStructureCechSheafFace_augment X q i
  have hj : ej ≫ dj = z := nativeSameFFiniteStructureCechSheafFace_augment X q j
  change Limits.prod.lift ej ei ≫
    ((Limits.prod.snd ≫ di) - (Limits.prod.fst ≫ dj)) = 0
  calc
    _ = (Limits.prod.lift ej ei ≫ Limits.prod.snd) ≫ di -
        (Limits.prod.lift ej ei ≫ Limits.prod.fst) ≫ dj := by
      simp only [Preadditive.comp_sub, Category.assoc]
      rfl
    _ = z - z := by rw [Limits.prod.lift_snd, Limits.prod.lift_fst, hi, hj]
    _ = 0 := sub_self z

theorem nativeSameFFiniteStructureCechSheafPairDeltaZero_augment_read
    (W : X.Opens) (x : chartSections W (nativeStructureModule X)) :
    ((nativeSameFFiniteStructureCechSheafPairDeltaZero X a b hab).val.app (op W)).hom
        (((nativeSameFFiniteStructureCechSheafPairAugment X a b hab).val.app (op W)).hom x) = 0 :=
  congrArg (fun m : nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafPairTerm X
      (nativeSameFFiniteStructureCechSheafOrderedPair X a b hab) => (m.val.app (op W)).hom x)
    (nativeSameFFiniteStructureCechSheafPairDeltaZero_augment X a b hab)

#print axioms nativeSameFFiniteStructureCechSheafPairDeltaZero_signed
#print axioms nativeSameFFiniteStructureCechSheafPairDeltaZero_read
#print axioms nativeSameFFiniteStructureCechSheafPairDeltaZero_augment
#print axioms nativeSameFFiniteStructureCechSheafPairDeltaZero_augment_read
end HigherReconstruction.D5ActualAffine
end
