import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetAfterD31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! The upper after coordinate on each incoming original color is the
actual Hom-to-false differential plus the same left twist coefficient.
Only its jet representative read and exact false slice are asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

/-- The actual mixed source label is i, and the only extra term is left
multiplication by the chosen partial twist on the literal false target. -/
def originalFirstPerturbLiteralJetMixedUpper31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (i : Bool) (J : ℕ) (n : ℤ) :
    M.literalPolyJetHomTerm31 S h i false J n →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1) :=
  (M.literalPolyJetArrows31 S h i false J).d n +
    M.literalPolyJetPMul31 S h i false false J (show 1 + n = n + 1 by omega)
      (M.literalPolyJetReduce31 S h false false J 1 ⟨W.w, W.grade⟩)

theorem originalFirstPerturbLiteralJetMixedUpper_reduce31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (i : Bool) (J : ℕ) (n : ℤ) (x : (M.morphisms i false S h).X n) :
    originalFirstPerturbLiteralJetMixedUpper31 M h W i J n
      (M.literalPolyJetReduce31 S h i false J n x) =
    M.literalPolyJetReduce31 S h i false J (n + 1)
      ((show ↥(polySpace k S (n + 1)) from (M.morphisms i false S h).d n x) +
        (show ↥(polySpace k S (n + 1)) from
          pmul S (show 1 + n = n + 1 by omega) (⟨W.w, W.grade⟩ : polySpace k S 1) x)) := by
  let wP : polySpace k S 1 := ⟨W.w, W.grade⟩
  let e : 1 + n = n + 1 := by omega
  have hd := M.literalPolyJetD_reduce31 S h i false J n x
  have hm := M.literalPolyJetPMul_mk31 S h i false false J e wP x
  exact (congrArg₂ (· + ·) hd hm).trans
    ((M.literalPolyJetReduce31 S h i false J (n + 1)).map_add _ _).symm

/-- At incoming false this recovers exactly the upper projection of the
same after map, on arbitrary inputs of both actual quotient terms. -/
theorem originalFirstPerturbLiteralJetMixedUpper_false31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h false false J n)
    (y : M.literalPolyJetHomTerm31 S h false false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedUpper31 M h N false J n x =
      (originalFirstPerturbLiteralJetAfterD31 M h hP J n (x, y)).1 := by
  let C := M.morphisms false false S h
  let a : _root_.Polynomial k := _root_.Polynomial.X ^ J
  obtain ⟨x₀, hx₀⟩ := (principalScalarSub31 C a n).mkQ_surjective x
  obtain ⟨y₀, hy₀⟩ := (principalScalarSub31 C a (n - 1)).mkQ_surjective y
  have hx : M.literalPolyJetReduce31 S h false false J n x₀ = x := hx₀
  have hy : M.literalPolyJetReduce31 S h false false J (n - 1) y₀ = y := hy₀
  rw [← hx, ← hy]
  exact (originalFirstPerturbLiteralJetMixedUpper_reduce31 M h N false J n x₀).trans
    (congrArg Prod.fst (originalFirstPerturbLiteralJetAfterD_reduce31 M h hP J n x₀ y₀)).symm

#print axioms originalFirstPerturbLiteralJetMixedUpper31
#print axioms originalFirstPerturbLiteralJetMixedUpper_reduce31
#print axioms originalFirstPerturbLiteralJetMixedUpper_false31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
