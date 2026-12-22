import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneSlopePacket31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneEvenAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneHighCurvature31

/-! Assemble the two original even-Hochschild Ω₁ curvature rows on their
literal signed wire pair. Only the polynomial *coefficient spaces* of
the exact original cuts are abstracted by the checked packet. No old
endpoint is bundled here; higher exterior curvature is discharged by
the original Ω₁ theorem, not by a coskeleton assumption. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

abbrev NativeHochEvenOmegaOneWires31 (P : Palette k I) (W : ℕ) :=
  DR.Hochschild.chain P .even (W:ℤ) 1 × DR.Hochschild.chain P .even (W:ℤ) 0

omit [CharZero k] in
def nativeHochEvenOmegaOne_curvatureRow31 (P : Palette k I) (W : ℕ)
    (z : NativeHochEvenOmegaOneWires31 P W) (m : ℕ) : Prop :=
  let V := Trunc P .even (W:ℤ) 1 m
  let E := Trunc P .even (W:ℤ) 2 m
  let D : V →ₗ[k] E := IntervalQuotient.d P .even (W:ℤ) 1 m
  let R : V →ₗ[k] V →ₗ[k] E := IntervalQuotient.b P .even (W:ℤ) 1 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let da : E ⊗[k] Polynomial k := D.rTensor (Polynomial k) x
  let b : E ⊗[k] Polynomial k := HigherReconstruction.OddRoof.CompletedInterval.bracket
    (k:=k) (V:=V) (U:=V) (W:=E) R x x
  da + (2:k)⁻¹ • b = 0

omit [CharZero k] in
def nativeHochEvenOmegaOne_evolutionRow31 (P : Palette k I) (W : ℕ)
    (z : NativeHochEvenOmegaOneWires31 P W) (m : ℕ) : Prop :=
  let V := Trunc P .even (W:ℤ) 1 m
  let U := Trunc P .even (W:ℤ) 0 m
  let D : U →ₗ[k] V := IntervalQuotient.d P .even (W:ℤ) 0 m
  let R : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P .even (W:ℤ) 1 0 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let dy : V ⊗[k] Polynomial k := D.rTensor (Polynomial k) y
  let b : V ⊗[k] Polynomial k := HigherReconstruction.OddRoof.CompletedInterval.bracket
    (k:=k) (V:=V) (U:=U) (W:=V) R x y
  Polynomial.derivative.lTensor V x = dy + b

theorem nativeHochEvenOmegaOne_curvatureCuts_iff31 (P : Palette k I) (W : ℕ)
    (z : NativeHochEvenOmegaOneWires31 P W) (m : ℕ) :
    let A := hochOps P W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (A.curv X 0).val m = 0 ↔ nativeHochEvenOmegaOne_curvatureRow31 P W z m := by
  intro A X
  exact nativeHochEvenOmegaOne_evenAt31 P W z m

theorem nativeHochEvenOmegaOne_slopeCuts_iff31 (P : Palette k I) (W : ℕ)
    (z : NativeHochEvenOmegaOneWires31 P W) (m : ℕ) :
    let A := hochOps P W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (A.curv X 1).val m = 0 ↔ nativeHochEvenOmegaOne_evolutionRow31 P W z m := by
  intro A X
  let V := Trunc P .even (W:ℤ) 1 m
  let U := Trunc P .even (W:ℤ) 0 m
  let D : U →ₗ[k] V := IntervalQuotient.d P .even (W:ℤ) 0 m
  let R : V →ₗ[k] U →ₗ[k] V := IntervalQuotient.b P .even (W:ℤ) 1 0 m
  let L : U →ₗ[k] V →ₗ[k] V :=
    Weight.χ k (-1:ℤ) • IntervalQuotient.b P .even (W:ℤ) 0 1 m
  let x : V ⊗[k] Polynomial k := z.1.val m
  let y : U ⊗[k] Polynomial k := z.2.val m
  let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
  have h : Line.OmegaOneSlopePacket31 D R L x y y₁
      ((A.horizontal X 1).val m) ((A.vertical X 1).val m)
      ((A.term X 1 0).val m) ((A.term X 1 1).val m) ((A.curv X 1).val m) :=
    nativeHochEvenOmegaOne_slopePacket31 P W z m
  exact h.certify

theorem nativeHochEvenOmegaOne_mc_iff_oldRows31 (P : Palette k I) (W : ℕ)
    (z : NativeHochEvenOmegaOneWires31 P W) :
    let A := hochOps P W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    A.MC X ↔ ∀ m, nativeHochEvenOmegaOne_curvatureRow31 P W z m ∧
      nativeHochEvenOmegaOne_evolutionRow31 P W z m := by
  intro A X
  rw [A.omegaOne_mc_iff_rows31]
  constructor
  · intro h m
    have h₀ : (A.curv X 0).val m = 0 := congrArg (fun t : A.One 1 0 => t.val m) h.1
    have h₁ : (A.curv X 1).val m = 0 := congrArg (fun t : A.One 1 1 => t.val m) h.2
    exact ⟨(nativeHochEvenOmegaOne_curvatureCuts_iff31 P W z m).mp h₀,
      (nativeHochEvenOmegaOne_slopeCuts_iff31 P W z m).mp h₁⟩
  · intro h
    constructor
    · apply Subtype.ext
      funext m
      exact (nativeHochEvenOmegaOne_curvatureCuts_iff31 P W z m).mpr (h m).1
    · apply Subtype.ext
      funext m
      exact (nativeHochEvenOmegaOne_slopeCuts_iff31 P W z m).mpr (h m).2

#print axioms nativeHochEvenOmegaOne_curvatureCuts_iff31
#print axioms nativeHochEvenOmegaOne_slopeCuts_iff31
#print axioms nativeHochEvenOmegaOne_mc_iff_oldRows31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
