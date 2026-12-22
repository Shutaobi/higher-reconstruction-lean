import HigherReconstruction.LKProduct
import HigherReconstruction.HHBarCharRaw

/-! The actual selected mixed multiplication used to feed the existing
Characteristic.RawDG bar-square proof. Its RawDG sign is negative
composition: the checked constructor writes +Koszul(g a) times its mul.
The elementary native composition itself and all endpoint labels are
unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalTower DiagonalClasses DiagonalEnriched
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

def selectedLHNegCompositionRows21 : List (Letter S) → Letters k (Letter S)
  | [⟨(i,j),p,a⟩,⟨(l,r),q,b⟩] =>
      if h : l = j then
        -encode S i r (p+q)
          (D.dg.m (show p+q=p+q from rfl) (B S i j p a) (B S j r q (h ▸ b)))
      else 0
  | _ => 0

def selectedLHNegComposition21 :
    Letters k (Letter S) →ₗ[k] Letters k (Letter S) →ₗ[k] Letters k (Letter S) :=
  Rectifier.pair (selectedLHNegCompositionRows21 S)

theorem selectedLHNegComposition_composable21 (i j l : Slot.{0}) (p q : ℤ)
    (x : (Ch S i j).X p) (y : (Ch S j l).X q) :
    selectedLHNegComposition21 S (encode S i j p x) (encode S j l q y) =
      -encode S i l (p+q) (D.dg.m rfl x y) := by
  have e : (selectedLHNegComposition21 S).compl₁₂ (linear S i j p) (linear S j l q) =
      -((D.dg.m (a:=S.labels.obj l) (b:=S.labels.obj j) (c:=S.labels.obj i)
        (show p+q=p+q from rfl)).compr₂ (linear S i l (p+q))) := by
    apply (B S i j p).ext
    intro a
    apply (B S j l q).ext
    intro b
    rw [LinearMap.compl₁₂_apply, linear_apply, linear_apply, encode_atom, encode_atom,
      selectedLHNegComposition21, Rectifier.pair_single]
    simp only [selectedLHNegCompositionRows21, pos, dif_pos True.intro,
      LinearMap.neg_apply, LinearMap.compr₂_apply, linear_apply]
  rw [← linear_apply, ← linear_apply, ← linear_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

theorem selectedLHNegComposition_broken21 (i j l r : Slot.{0}) (p q : ℤ)
    (h : l ≠ j) (x : (Ch S i j).X p) (y : (Ch S l r).X q) :
    selectedLHNegComposition21 S (encode S i j p x) (encode S l r q y) = 0 := by
  have e : (selectedLHNegComposition21 S).compl₁₂ (linear S i j p) (linear S l r q) = 0 := by
    apply (B S i j p).ext
    intro a
    apply (B S l r q).ext
    intro b
    rw [LinearMap.compl₁₂_apply, linear_apply, linear_apply, encode_atom, encode_atom,
      selectedLHNegComposition21, Rectifier.pair_single]
    simp only [selectedLHNegCompositionRows21, pos, dif_neg h, LinearMap.zero_apply]
  rw [← linear_apply, ← linear_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

theorem selectedLHNegComposition_signed21 (a b : Letter S) :
    -(raw S [a,b]) = koszulSign k (g S a) •
      selectedLHNegComposition21 S (Finsupp.single a 1) (Finsupp.single b 1) := by
  rw [selectedLHNegComposition21, Rectifier.pair_single]
  rcases a with ⟨⟨i,j⟩,p,a⟩
  rcases b with ⟨⟨l,r⟩,q,b⟩
  by_cases hl : l = j
  · subst l
    simp only [raw, mult, selectedLHNegCompositionRows21, dif_pos True.intro, g, smul_neg]
  · simp only [raw, mult, selectedLHNegCompositionRows21, dif_neg hl, neg_zero, smul_zero]

theorem selectedLHConstructedRawDG_rows21 (A : Characteristic.RawDG k (g S))
    (d : A.d = unary (raw S)) (m : A.mul = selectedLHNegComposition21 S) :
    A.m = -(raw S) := by
  funext w
  match w with
  | [] => simp [Characteristic.RawDG.m, raw]
  | [a] =>
    change -A.d (Finsupp.single a 1) = -(raw S [a])
    rw [d, unary_single]
  | [a,b] =>
    change koszulSign k (g S a) • A.mul (Finsupp.single a 1) (Finsupp.single b 1) =
      -(raw S [a,b])
    rw [m]
    exact (selectedLHNegComposition_signed21 S a b).symm
  | a::b::c::w => simp [Characteristic.RawDG.m, raw]

#print axioms selectedLHNegComposition_composable21
#print axioms selectedLHNegComposition_broken21
#print axioms selectedLHNegComposition_signed21
#print axioms selectedLHConstructedRawDG_rows21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
