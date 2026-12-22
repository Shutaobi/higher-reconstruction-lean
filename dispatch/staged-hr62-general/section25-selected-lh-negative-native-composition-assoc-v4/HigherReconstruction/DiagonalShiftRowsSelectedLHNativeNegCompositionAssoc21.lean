import HigherReconstruction.DiagonalShiftRowsSelectedLHNativeNegComposition21

/-! Associativity of the exact negative native composition used by the
selected RawDG model. The proof uses the original Table.assoc on matching
blocks and the same broken-entry zero on the other basis triples. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

private theorem selectedLHNativeComposition_degree21 (i j l : Slot.{0}) {p q n : ℤ}
    (e : p+q=n) (x : (Ch S i j).X p) (y : (Ch S j l).X q) :
    encode S i l n (D.dg.m e x y) = encode S i l (p+q) (D.dg.m rfl x y) := by
  subst n
  rfl

theorem selectedLHNegComposition_assocPath21 (i j l t : Slot.{0}) (p q r : ℤ)
    (x : (Ch S i j).X p) (y : (Ch S j l).X q) (z : (Ch S l t).X r) :
    selectedLHNegComposition21 S
        (selectedLHNegComposition21 S (encode S i j p x) (encode S j l q y)) (encode S l t r z) =
      selectedLHNegComposition21 S
        (encode S i j p x) (selectedLHNegComposition21 S (encode S j l q y) (encode S l t r z)) := by
  rw [selectedLHNegComposition_composable21 S i j l p q x y,
    selectedLHNegComposition_composable21 S j l t q r y z,
    map_neg, LinearMap.neg_apply, map_neg,
    selectedLHNegComposition_composable21 S i l t (p+q) r (D.dg.m rfl x y) z,
    selectedLHNegComposition_composable21 S i j t p (q+r) x (D.dg.m rfl y z)]
  rw [neg_neg, neg_neg]
  rw [D.dg.assoc (show p+q=p+q from rfl) (show (p+q)+r=(p+q)+r from rfl) x y z]
  exact selectedLHNativeComposition_degree21 S i j t (by omega) x (D.dg.m rfl y z)

private theorem selectedLHNegComposition_assocAtoms21 (a b c : Letter S) :
    selectedLHNegComposition21 S (selectedLHNegComposition21 S
      (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
    selectedLHNegComposition21 S (Finsupp.single a 1) (selectedLHNegComposition21 S
      (Finsupp.single b 1) (Finsupp.single c 1)) := by
  rcases a with ⟨⟨i,j⟩,p,a⟩
  rcases b with ⟨⟨l,t⟩,q,b⟩
  rcases c with ⟨⟨u,v⟩,r,c⟩
  change selectedLHNegComposition21 S
      (selectedLHNegComposition21 S (Finsupp.single (pos S i j p a) 1)
        (Finsupp.single (pos S l t q b) 1)) (Finsupp.single (pos S u v r c) 1) =
    selectedLHNegComposition21 S (Finsupp.single (pos S i j p a) 1)
      (selectedLHNegComposition21 S (Finsupp.single (pos S l t q b) 1)
        (Finsupp.single (pos S u v r c) 1))
  simp only [← encode_atom]
  by_cases h₁ : l = j
  · subst l
    by_cases h₂ : u = t
    · subst u
      exact selectedLHNegComposition_assocPath21 S i j t v p q r
        (B S i j p a) (B S j t q b) (B S t v r c)
    · rw [selectedLHNegComposition_composable21 S i j t p q,
        selectedLHNegComposition_broken21 S j t u v q r h₂,
        map_neg, LinearMap.neg_apply, map_zero,
        selectedLHNegComposition_broken21 S i t u v (p+q) r h₂, neg_zero]
  · rw [selectedLHNegComposition_broken21 S i j l t p q h₁,
      map_zero, LinearMap.zero_apply]
    by_cases h₂ : u = t
    · subst u
      rw [selectedLHNegComposition_composable21 S l t v q r, map_neg,
        selectedLHNegComposition_broken21 S i j l v p (q+r) h₁, neg_zero]
    · rw [selectedLHNegComposition_broken21 S l t u v q r h₂, map_zero]

theorem selectedLHNegComposition_assoc21 (x y z : Letters k (Letter S)) :
    selectedLHNegComposition21 S (selectedLHNegComposition21 S x y) z =
      selectedLHNegComposition21 S x (selectedLHNegComposition21 S y z) := by
  let L := Letters k (Letter S)
  let m : L →ₗ[k] L →ₗ[k] L := selectedLHNegComposition21 S
  let left : L →ₗ[k] L →ₗ[k] L →ₗ[k] L := m.compr₂ m
  let right : L →ₗ[k] L →ₗ[k] L →ₗ[k] L :=
    { toFun := fun x => m.compr₂ (m x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro a
        apply LinearMap.ext
        intro b
        simp only [LinearMap.compr₂_apply, map_add, LinearMap.add_apply]
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro a
        apply LinearMap.ext
        intro b
        simp only [LinearMap.compr₂_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have e : left = right := by
    refine HHBarMap.ext_letter (k := k) (A := Letter S)
      (V := L →ₗ[k] L →ₗ[k] L) (φ := left) (ψ := right) ?_
    intro a
    refine HHBarMap.ext_letter (k := k) (A := Letter S) (V := L →ₗ[k] L)
      (φ := left (Finsupp.single a (1 : k)))
      (ψ := right (Finsupp.single a (1 : k))) ?_
    intro b
    refine HHBarMap.ext_letter (k := k) (A := Letter S) (V := L)
      (φ := left (Finsupp.single a (1 : k)) (Finsupp.single b (1 : k)))
      (ψ := right (Finsupp.single a (1 : k)) (Finsupp.single b (1 : k))) ?_
    intro c
    exact selectedLHNegComposition_assocAtoms21 S a b c
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun e x) y) z

#print axioms selectedLHNegComposition_assocPath21
#print axioms selectedLHNegComposition_assoc21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
