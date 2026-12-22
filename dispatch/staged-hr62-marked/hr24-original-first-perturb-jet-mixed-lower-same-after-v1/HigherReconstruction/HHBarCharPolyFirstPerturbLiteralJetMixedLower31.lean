import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedUpper31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttach31

/-! The lower after entry is the same partial twist on Hom(i,false), with
the original negative shift. The old false slice is read back, not replaced. -/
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

omit [CharZero k] in
private def originalFirstPerturbMixedPolyRegrade31 (S : Finset I) {p q : ℤ} (e : p = q)
    (x : polySpace k S p) : polySpace k S q := e ▸ x

omit [CharZero k] in
private theorem originalFirstPerturbMixedPolyRegrade_val31 (S : Finset I) {p q : ℤ}
    (e : p = q) (x : polySpace k S p) :
    (originalFirstPerturbMixedPolyRegrade31 S e x).val = x.val := by
  subst q
  rfl

private def originalFirstPerturbMixedJetRegrade31 (M : Omission T b) (h : S ⊆ T)
    (i : Bool) (J : ℕ) {p q : ℤ} (e : p = q) :
    M.literalPolyJetHomTerm31 S h i false J p →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J q := by
  subst q
  exact LinearMap.id

private theorem originalFirstPerturbMixedJetRegrade_reduce31 (M : Omission T b) (h : S ⊆ T)
    (i : Bool) (J : ℕ) {p q : ℤ} (e : p = q) (x : polySpace k S p) :
    originalFirstPerturbMixedJetRegrade31 M h i J e
        (M.literalPolyJetReduce31 S h i false J p x) =
      M.literalPolyJetReduce31 S h i false J q (originalFirstPerturbMixedPolyRegrade31 S e x) := by
  subst q
  rfl

/-- The shifted lower entry is minus the same mixed upper differential in
degree n-1, reindexed to the literal lower output degree n+1-1. -/
def originalFirstPerturbLiteralJetMixedLower31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (i : Bool) (J : ℕ) (n : ℤ) :
    M.literalPolyJetHomTerm31 S h i false J (n - 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + 1 - 1) :=
  (originalFirstPerturbMixedJetRegrade31 M h i J (show n - 1 + 1 = n + 1 - 1 by omega)).comp
    (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1)))

theorem originalFirstPerturbLiteralJetMixedLower_reduce31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (i : Bool) (J : ℕ) (n : ℤ)
    (y : (M.morphisms i false S h).X (n - 1)) :
    let t : polySpace k S (n - 1 + 1) :=
      (show ↥(polySpace k S (n - 1 + 1)) from (M.morphisms i false S h).d (n - 1) y) +
        pmul S (show 1 + (n - 1) = n - 1 + 1 by omega)
          (⟨W.w, W.grade⟩ : polySpace k S 1) y
    originalFirstPerturbLiteralJetMixedLower31 M h W i J n
        (M.literalPolyJetReduce31 S h i false J (n - 1) y) =
      M.literalPolyJetReduce31 S h i false J (n + 1 - 1)
        (originalFirstPerturbMixedPolyRegrade31 S (show n - 1 + 1 = n + 1 - 1 by omega) (-t)) := by
  intro t
  let e : n - 1 + 1 = n + 1 - 1 := by omega
  let q := M.literalPolyJetReduce31 S h i false J (n - 1 + 1)
  have hU : originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1)
      (M.literalPolyJetReduce31 S h i false J (n - 1) y) = q t :=
    originalFirstPerturbLiteralJetMixedUpper_reduce31 M h W i J (n - 1) y
  calc
    _ = originalFirstPerturbMixedJetRegrade31 M h i J e (-(q t)) :=
      congrArg (fun z => originalFirstPerturbMixedJetRegrade31 M h i J e (-z)) hU
    _ = originalFirstPerturbMixedJetRegrade31 M h i J e (q (-t)) :=
      congrArg (fun z => originalFirstPerturbMixedJetRegrade31 M h i J e z) (q.map_neg t).symm
    _ = _ := originalFirstPerturbMixedJetRegrade_reduce31 M h i J e (-t)

theorem originalFirstPerturbLiteralJetMixedLower_false_reduce31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h)) (J : ℕ) (n : ℤ)
    (y : polySpace k S (n - 1)) :
    originalFirstPerturbLiteralJetMixedLower31 M h W false J n
        (M.literalPolyJetReduce31 S h false false J (n - 1) y) =
      M.literalPolyJetReduce31 S h false false J (n + 1 - 1)
        (originalFirstPerturbPolynomialLower31 M h W n y) := by
  let t := originalFirstPerturbPolynomialUpper31 M h W (n - 1) y
  let e : n - 1 + 1 = n + 1 - 1 := by omega
  have he : originalFirstPerturbMixedPolyRegrade31 S e (-t) =
      originalFirstPerturbPolynomialLower31 M h W n y := by
    apply Subtype.ext
    exact (originalFirstPerturbMixedPolyRegrade_val31 S e (-t)).trans
      ((congrArg (fun z : k → ordinary k I => -z)
        (originalFirstPerturbPolynomialUpper_read31 M h W (n - 1) y)).trans
        (originalFirstPerturbPolynomialLower_read31 M h W n y).symm)
  exact (originalFirstPerturbLiteralJetMixedLower_reduce31 M h W false J n y).trans
    (congrArg (fun z : polySpace k S (n + 1 - 1) =>
      M.literalPolyJetReduce31 S h false false J (n + 1 - 1) z) he)

/-- At incoming false, attaching plus the mixed negative shift gives
exactly the second projection of the already chosen literal jet after map. -/
theorem originalFirstPerturbLiteralJetMixedLower_false_after31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h false false J n)
    (y : M.literalPolyJetHomTerm31 S h false false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedAttach31 M h hP false J n x +
        originalFirstPerturbLiteralJetMixedLower31 M h N false J n y =
      (originalFirstPerturbLiteralJetAfterD31 M h hP J n (x, y)).2 := by
  let C := M.morphisms false false S h
  let a : _root_.Polynomial k := _root_.Polynomial.X ^ J
  obtain ⟨x₀, hx₀⟩ := (principalScalarSub31 C a n).mkQ_surjective x
  obtain ⟨y₀, hy₀⟩ := (principalScalarSub31 C a (n - 1)).mkQ_surjective y
  have hx : M.literalPolyJetReduce31 S h false false J n x₀ = x := hx₀
  have hy : M.literalPolyJetReduce31 S h false false J (n - 1) y₀ = y := hy₀
  rw [← hx, ← hy]
  have hA := originalFirstPerturbLiteralJetMixedAttach_reduce31 M h hP false J n x₀
  have hL := originalFirstPerturbLiteralJetMixedLower_false_reduce31 M h N J n y₀
  exact (congrArg₂ (· + ·) hA hL).trans
    (((M.literalPolyJetReduce31 S h false false J (n + 1 - 1)).map_add _ _).symm.trans
      (congrArg Prod.snd (originalFirstPerturbLiteralJetAfterD_reduce31 M h hP J n x₀ y₀)).symm)

#print axioms originalFirstPerturbLiteralJetMixedLower31
#print axioms originalFirstPerturbLiteralJetMixedLower_reduce31
#print axioms originalFirstPerturbLiteralJetMixedLower_false_reduce31
#print axioms originalFirstPerturbLiteralJetMixedLower_false_after31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
