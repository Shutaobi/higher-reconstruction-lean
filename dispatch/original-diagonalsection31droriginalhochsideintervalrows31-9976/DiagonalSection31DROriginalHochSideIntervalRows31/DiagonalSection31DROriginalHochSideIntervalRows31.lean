import HigherReconstruction.DiagonalSection31DROriginalFixedStrictMCMaps31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenReads31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvenCompare31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneSlopePacket31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighCurvature31

/-! Read the two frozen completed interval rows on the same side-native
Ω₁ curvature. The common Ω₁ polynomial theory already proved supplies
the unshifted row comparison and the signed slope certificate. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (bracket ev)
open scoped TensorProduct
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

open HigherReconstruction.BarCoderivation (koszulSign)

abbrev OriginalHochSideWires31 (P : Palette k I) (j : Side) (W : ℕ) :=
  DR.Hochschild.chain P j (W:ℤ) 1 × DR.Hochschild.chain P j (W:ℤ) 0

omit [CharZero k] in
def originalHochSideCurvatureRow31 (P : Palette k I) (j : Side) (W : ℕ)
    (z : OriginalHochSideWires31 P j W) (m : ℕ) : Prop :=
  let V := Trunc P j (W:ℤ) 1 m
  let E := Trunc P j (W:ℤ) 2 m
  let D : V →ₗ[k] E := IntervalQuotient.d P j (W:ℤ) 1 m
  let R : V →ₗ[k] V →ₗ[k] E := IntervalQuotient.b P j (W:ℤ) 1 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  D.rTensor (Polynomial k) x + (2:k)⁻¹ •
    HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k) (V:=V) (U:=V) (W:=E) R x x = 0

omit [CharZero k] in
def originalHochSideEvolutionRow31 (P : Palette k I) (j : Side) (W : ℕ)
    (z : OriginalHochSideWires31 P j W) (m : ℕ) : Prop :=
  let V := Trunc P j (W:ℤ) 1 m
  let U := Trunc P j (W:ℤ) 0 m
  let D : U →ₗ[k] V := IntervalQuotient.d P j (W:ℤ) 0 m
  let R : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P j (W:ℤ) 1 0 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  Polynomial.derivative.lTensor V x = D.rTensor (Polynomial k) y +
    HigherReconstruction.OddRoof.CompletedInterval.bracket (k:=k) (V:=V) (U:=U) (W:=V) R x y

omit [CharZero k] in
private theorem originalHochSide_bracket_swap31 (P : Palette k I) (j : Side) (W m : ℕ)
    (x : Trunc P j (W:ℤ) 1 m) (y : Trunc P j (W:ℤ) 0 m) :
    (Weight.χ k (-1:ℤ) • IntervalQuotient.b P j (W:ℤ) 0 1 m) y x =
      IntervalQuotient.b P j (W:ℤ) 1 0 m x y := by
  simp only [LinearMap.smul_apply, show Weight.χ k (-1) = (-1:k) by simp [Weight.χ],neg_one_smul]
  obtain ⟨u,rfl⟩ := (layer P j (W:ℤ) 1 m).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (layer P j (W:ℤ) 0 m).mkQ_surjective y
  change -(IntervalQuotient.b P j (W:ℤ) 0 1 m (IntervalQuotient.cut P j (W:ℤ) 0 m v)
      (IntervalQuotient.cut P j (W:ℤ) 1 m u)) =
    IntervalQuotient.b P j (W:ℤ) 1 0 m (IntervalQuotient.cut P j (W:ℤ) 1 m u)
      (IntervalQuotient.cut P j (W:ℤ) 0 m v)
  rw [IntervalQuotient.cut_b,IntervalQuotient.cut_b]
  have e : IntervalQuotient.B P j (W:ℤ) 0 1 v u =
      -(IntervalQuotient.B P j (W:ℤ) 1 0 u v) := by
    apply Subtype.ext
    simpa only [IntervalQuotient.B_val,Submodule.coe_neg,br,
      show koszulSign k (0*1) = (1:k) by simp [koszulSign],one_smul] using
      (HigherReconstruction.OddRoof.Taylor.skew
        (HigherReconstruction.Characteristic.Unfold.wt j.parity P.g) 0 1 v.val u.val)
  rw [e,map_neg,neg_neg]
  rfl

private theorem originalHochSide_curvatureCut_iff31 (P : Palette k I) (j : Side) (W : ℕ)
    (z : OriginalHochSideWires31 P j W) (m : ℕ) :
    let A := originalHochSideOps31 P j W
    (A.curv (A.omegaWireCoords31 z) 0).val m = 0 ↔ originalHochSideCurvatureRow31 P j W z m := by
  intro A
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Trunc P j (W:ℤ) 1 m
  let E := Trunc P j (W:ℤ) 2 m
  let D : V →ₗ[k] E := IntervalQuotient.d P j (W:ℤ) 1 m
  let R : V →ₗ[k] V →ₗ[k] E := IntervalQuotient.b P j (W:ℤ) 1 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let x₀ : V ⊗[k] ↥(piece k 1 0) := (Line.polyPiece31 k).lTensor V x
  have hh : (A.horizontal X 0).val m =
      D.rTensor (Forms k 1) ((Line.poly31 k).toLinearMap.lTensor V x) := by
    change D.rTensor (Forms k 1) ((A.read X 0).val m) = _
    exact congrArg (D.rTensor (Forms k 1)) (A.omegaOne_readEvenCut31 z m)
  have hb : (A.term X 0 0).val m = HRForms.binary (A:=V) (B:=V) (C:=E) 1 0 0 0 R x₀ x₀ := by
    have e : (A.pair 0 0).raw m = R := by
      change Weight.χ k (0:ℤ) • IntervalQuotient.b P j (W:ℤ) 1 1 m = _
      rw [show Weight.χ k (0:ℤ) = (1:k) by simp [Weight.χ],one_smul]
    exact (A.omegaOne_termEvenCut31 z m).trans
      (congrArg (fun F : V →ₗ[k] V →ₗ[k] E => HRForms.binary 1 0 0 0 F x₀ x₀) e)
  exact Line.even_fromOriginalReads31 D R x ((A.horizontal X 0).val m)
    ((A.term X 0 0).val m) ((A.curv X 0).val m) (A.omegaOne_curvEvenCut_read31 X m) hh hb

private theorem originalHochSide_evolutionCut_iff31 (P : Palette k I) (j : Side) (W : ℕ)
    (z : OriginalHochSideWires31 P j W) (m : ℕ) :
    let A := originalHochSideOps31 P j W
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔ originalHochSideEvolutionRow31 P j W z m := by
  intro A
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Trunc P j (W:ℤ) 1 m
  let U := Trunc P j (W:ℤ) 0 m
  let D : U →ₗ[k] V := IntervalQuotient.d P j (W:ℤ) 0 m
  let R : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P j (W:ℤ) 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V := Weight.χ k (-1:ℤ) • IntervalQuotient.b P j (W:ℤ) 0 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let x₀ : V ⊗[k] ↥(piece k 1 0) := (Line.polyPiece31 k).lTensor V x
  let y₁ : U ⊗[k] ↥(piece k 1 1) := (A.D 0).omegaSignedOddAt31 z.2 m
  have hh : (A.horizontal X 1).val m = D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U y₁) := by
    change D.rTensor (Forms k 1) ((piece k 1 1).subtype.lTensor U ((X 1).val m)) = _
    have h : (X 1).val m = y₁ := A.omegaWireCoords_signedOddAt31 z m
    rw [h]
  have rR : (A.pair 0 (-1)).raw m = R := by
    change Weight.χ k (0:ℤ) • IntervalQuotient.b P j (W:ℤ) 1 0 m = _
    rw [show Weight.χ k (0:ℤ) = (1:k) by simp [Weight.χ],one_smul]
  have hR : (A.term X 1 0).val m = HRForms.binary (A:=V) (B:=U) (C:=V) 1 (-1) 0 1 R x₀ y₁ :=
    ((A.omegaWireCoords_mixedAt31 z m).1).trans
      (congrArg (fun F : V →ₗ[k] U →ₗ[k] V => HRForms.binary 1 (-1) 0 1 F x₀ y₁) rR)
  have hL : (A.term X 1 1).val m = HRForms.binary (A:=U) (B:=V) (C:=V) 1 0 1 0 L y₁ x₀ :=
    (A.omegaWireCoords_mixedAt31 z m).2
  have h : Line.OmegaOneSlopePacket31 (k:=k) (V:=V) (U:=U) D R L x y y₁
      ((A.horizontal X 1).val m) ((A.vertical X 1).val m)
      ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m) :=
    { sum_read := A.omegaOne_curvCut_read31 X m
      horizontal_read := hh
      vertical_read := A.omegaWireCoords_verticalAt31 z m
      right_read := hR
      left_read := hL
      odd_read := (A.D 0).omegaSignedOddAt_eq_neg31 z.2 m
      swap := originalHochSide_bracket_swap31 P j W m }
  exact h.certify

theorem originalHochSide_mc_iff_rows31 (P : Palette k I) (j : Side) (W : ℕ)
    (z : OriginalHochSideWires31 P j W) :
    let A := originalHochSideOps31 P j W
    A.MC (A.omegaWireCoords31 z) ↔ ∀ m,
      originalHochSideCurvatureRow31 P j W z m ∧ originalHochSideEvolutionRow31 P j W z m := by
  intro A
  let X : A.Zero 1 := A.omegaWireCoords31 z
  change A.MC X ↔ _
  rw [A.omegaOne_mc_iff_rows31]
  constructor
  · intro h m
    have h₀ : (A.curv X 0).val m = 0 := congrArg (fun t : A.One 1 0 => t.val m) h.1
    have h₁ : (A.curv X 1).val m = 0 := congrArg (fun t : A.One 1 1 => t.val m) h.2
    exact ⟨(originalHochSide_curvatureCut_iff31 P j W z m).mp h₀,
      (originalHochSide_evolutionCut_iff31 P j W z m).mp h₁⟩
  · intro h
    constructor
    · apply Subtype.ext
      funext m
      exact (originalHochSide_curvatureCut_iff31 P j W z m).mpr (h m).1
    · apply Subtype.ext
      funext m
      exact (originalHochSide_evolutionCut_iff31 P j W z m).mpr (h m).2

#print axioms originalHochSide_bracket_swap31
#print axioms originalHochSide_curvatureCut_iff31
#print axioms originalHochSide_evolutionCut_iff31
#print axioms originalHochSide_mc_iff_rows31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
