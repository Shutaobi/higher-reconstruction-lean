import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticDefectTerms31

/-! The three nontrivial quadratic cuts of the same actual
four-letter basis word read the three original 7948 target terms.
This is independent of all source insertions. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

omit [Fintype I] in
theorem originalFlatQuadraticFour31 {B : Type} (h : B → ℤ) (F : Rows k I B)
    (empty : F [] = 0) (i j l o : B) :
    quadratic h F [i,j,l,o] =
      koszulSign k (h i) • Square.product (F [i]) (F [j,l,o]) +
        (koszulSign k (h i+h j) • Square.product (F [i,j]) (F [l,o]) +
        koszulSign k (h i+h j+h l) • Square.product (F [i,j,l]) (F [o])) := by
  have hcuts : splits [i,j,l,o] =
      [([],[i,j,l,o]),([i],[j,l,o]),([i,j],[l,o]),([i,j,l],[o]),([i,j,l,o],[])] := rfl
  have z₁ (x : Square.Flat k I) : Square.product 0 x = 0 := by simp [Square.product]
  have z₂ (x : Square.Flat k I) : Square.product x 0 = 0 := by simp [Square.product]
  have hd₁ : degree h [i] = h i := by simp [degree]
  have hd₂ : degree h [i,j] = h i+h j := by simp [degree]
  have hd₃ : degree h [i,j,l] = h i+h j+h l := by simp [degree,add_assoc]
  simp only [quadratic,hcuts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    empty,z₁,z₂,smul_zero,zero_add,add_zero,hd₁,hd₂,hd₃]

theorem originalQuarticWord_quadratic_read31 {p q r s n : ℤ}
    (g : KoszulQuarticDegreeFrame31 p q r s n)
    (i : J I p) (j : J I q) (l : J I r) (o : J I s) :
    let T := actualKoszulQuarticWordTerms31 A g
      (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single o 1)
    quadratic wgt G [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩,⟨s,o⟩] =
      into b false (n+1) (T.q13+T.q22+T.q31) := by
  have exy := g.xy
  have eyz := g.yz
  have ezw := g.zw
  have el := g.xyz
  have er := g.yzw
  have ht := g.total
  have el' : p+(g.v+1)=(g.a+1)+1 := by omega
  have er' : q+(g.l+1)=(g.c+1)+1 := by omega
  have h13 : p+g.c=n+1 := by omega
  have h22 : g.u+g.l=n+1 := by omega
  have h31 : g.a+s=n+1 := by omega
  let x := (Pi.single i 1 : J I p → k)
  let y := (Pi.single j 1 : J I q → k)
  let z := (Pi.single l 1 : J I r → k)
  let w := (Pi.single o 1 : J I s → k)
  let T := actualKoszulQuarticWordTerms31 A g x y z w
  have q13 : into b false (n+1) T.q13 =
      koszulSign k (p-1) • Square.product (G [⟨p,i⟩]) (G [⟨q,j⟩,⟨r,l⟩,⟨s,o⟩]) := by
    change into b false (n+1) (koszulQuarticOuterFront31 A eyz ezw er er' h13 x y z w) = _
    rw [koszulQuarticOuterFront31,map_smul,into_mul,originalShortBasisFlat_unary31 A p i,
      originalShortBasisFlat_ternary31 A eyz ezw er er' j l o]
  have q22 : into b false (n+1) T.q22 =
      koszulSign k ((p-1)+(q-1)) • Square.product (G [⟨p,i⟩,⟨q,j⟩]) (G [⟨r,l⟩,⟨s,o⟩]) := by
    change into b false (n+1) (koszulQuarticMiddleCut31 A exy ezw h22 x y z w) = _
    rw [originalShortBasisFlat_binary31 A exy i j,originalShortBasisFlat_binary31 A ezw l o]
    exact koszulQuarticMiddleCut_flat31 A exy ezw h22 x y z w
  have q31 : into b false (n+1) T.q31 =
      koszulSign k ((p-1)+(q-1)+(r-1)) • Square.product (G [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]) (G [⟨s,o⟩]) := by
    change into b false (n+1) (koszulQuarticOuterRear31 A exy eyz el el' h31 x y z w) = _
    rw [koszulQuarticOuterRear31,map_smul,into_mul,
      originalShortBasisFlat_ternary31 A exy eyz el el' i j l,originalShortBasisFlat_unary31 A s o]
  change quadratic wgt G [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩,⟨s,o⟩] =
    into b false (n+1) (T.q13+T.q22+T.q31)
  rw [originalFlatQuadraticFour31 wgt G (originalShortBasisFlat_nil31 A),
    map_add,map_add,q13,q22,q31]
  simp only [susp,add_assoc]

#print axioms originalFlatQuadraticFour31
#print axioms originalQuarticWord_quadratic_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
