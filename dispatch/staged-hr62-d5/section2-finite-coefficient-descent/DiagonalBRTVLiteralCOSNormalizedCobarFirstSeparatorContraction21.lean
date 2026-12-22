import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorSelector21

/-! Contract the fixed ordered two-letter slice after quotienting by
the original singleton image: merge the first separator with its
literal cobar sign. The identity is restricted to these two cells. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobFirstSeparatorH21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobAfterSingleton21 k u →ₗ[k] normalizedCobAfterSingleton21 k u :=
  (normalizedCobFirstSeparatorSelector21 u a b ha hb).smulRight
    (koszulSign k (susp J a+1) • normalizedCobAfterSingletonUncut21 k u a b)

theorem normalizedCobFirstSeparatorH_uncut21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobFirstSeparatorH21 u a b ha hb (normalizedCobAfterSingletonUncut21 k u a b) = 0 := by
  change normalizedCobFirstSeparatorSelector21 u a b ha hb (normalizedCobAfterSingletonUncut21 k u a b) •
    (koszulSign k (susp J a+1) • normalizedCobAfterSingletonUncut21 k u a b) = 0
  rw [normalizedCobFirstSeparatorSelector_uncut21,zero_smul]

theorem normalizedCobFirstSeparatorH_cut21 (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) :
    normalizedCobFirstSeparatorH21 u a b ha hb (normalizedCobAfterSingletonCut21 k u a b) =
      koszulSign k (susp J a+1) • normalizedCobAfterSingletonUncut21 k u a b := by
  change normalizedCobFirstSeparatorSelector21 u a b ha hb (normalizedCobAfterSingletonCut21 k u a b) •
    (koszulSign k (susp J a+1) • normalizedCobAfterSingletonUncut21 k u a b) = _
  rw [normalizedCobFirstSeparatorSelector_cut21,one_smul]

theorem normalizedCobPairContraction21 (st : StrictMinimal (susp J) u m)
    (a b : Sigma J) (ha : a ≠ u) (hb : b ≠ u) (r s : k) :
    let v := r • normalizedCobAfterSingletonUncut21 k u a b +
      s • normalizedCobAfterSingletonCut21 k u a b
    normalizedCobAfterSingletonD21 u st (normalizedCobFirstSeparatorH21 u a b ha hb v) +
      normalizedCobFirstSeparatorH21 u a b ha hb (normalizedCobAfterSingletonD21 u st v) = v := by
  let Q := normalizedCobAfterSingleton21 k u
  let D := normalizedCobAfterSingletonD21 u st
  let H := normalizedCobFirstSeparatorH21 (k:=k) u a b ha hb
  let x := normalizedCobAfterSingletonUncut21 k u a b
  let y := normalizedCobAfterSingletonCut21 k u a b
  let e : k := koszulSign k (susp J a+1)
  have hDx : D x = e • y := normalizedCobAfterSingletonD_uncut21 u st a b
  have hDy : D y = 0 := normalizedCobAfterSingletonD_cut21 u st a b
  have hHx : H x = 0 := normalizedCobFirstSeparatorH_uncut21 u a b ha hb
  have hHy : H y = e • x := normalizedCobFirstSeparatorH_cut21 u a b ha hb
  have hsign (z : Q) : e • (e • z) = z :=
    BarDesuspension.sign_smul_involutive (k:=k) (susp J a+1) z
  have hH : H (r • x + s • y) = s • (e • x) := by
    simp only [map_add,map_smul,hHx,hHy,smul_zero,zero_add]
  have hD : D (r • x + s • y) = r • (e • y) := by
    simp only [map_add,map_smul,hDx,hDy,smul_zero,add_zero]
  change D (H (r • x + s • y)) + H (D (r • x + s • y)) = r • x + s • y
  calc
    _ = D (s • (e • x)) + H (r • (e • y)) :=
      congrArg₂ (fun v w : Q => D v + H w) hH hD
    _ = s • y + r • x := by simp only [map_smul,hDx,hHy,hsign]
    _ = _ := add_comm _ _

#print axioms normalizedCobFirstSeparatorH_uncut21
#print axioms normalizedCobFirstSeparatorH_cut21
#print axioms normalizedCobPairContraction21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
