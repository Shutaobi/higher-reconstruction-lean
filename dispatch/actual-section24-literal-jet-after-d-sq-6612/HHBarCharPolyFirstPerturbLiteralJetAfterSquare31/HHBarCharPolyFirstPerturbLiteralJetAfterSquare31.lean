import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetAfterD31
import HigherReconstruction.HHBarCharPolyFirstPerturbConeVectorRead31

/-! Square zero for the same two-coordinate literal jet differential. The
proof lifts each quotient coordinate and uses the original after cone's sq. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

/-- The literal after-square vanishes on arbitrary jet elements, not just on
one specific representative pair. No right action or new cell is needed. -/
theorem originalFirstPerturbLiteralJetAfterD_sq31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ)
    (z : (M.literalPolyJetArrows31 S h false false J).X n ×
      (M.literalPolyJetArrows31 S h false false J).X (n - 1)) :
    originalFirstPerturbLiteralJetAfterD31 M h hP J (n + 1)
      (originalFirstPerturbLiteralJetAfterD31 M h hP J n z) = 0 := by
  let C := M.morphisms false false S h
  let a : _root_.Polynomial k := _root_.Polynomial.X ^ J
  obtain ⟨x, hx⟩ := (principalScalarSub31 C a n).mkQ_surjective z.1
  obtain ⟨y, hy⟩ := (principalScalarSub31 C a (n - 1)).mkQ_surjective z.2
  have hz : (M.literalPolyJetReduce31 S h false false J n x,
      M.literalPolyJetReduce31 S h false false J (n - 1) y) = z :=
    Prod.ext hx hy
  let w := (originalFirstPerturbPolynomialUpper31 M h N n x,
    originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x +
      originalFirstPerturbPolynomialLower31 M h N n y)
  let t := (originalFirstPerturbPolynomialUpper31 M h N (n + 1) w.1,
    originalFirstPerturbPolynomialAttach31 M h (n + 1) hP.2.1 w.1 +
      originalFirstPerturbPolynomialLower31 M h N (n + 1) w.2)
  have hW : (w.1.val, w.2.val) = hP.after.cone.d (x.val, y.val) :=
    originalFirstPerturbPolynomialCone_after_vector_read31 M h hP n x y
  have hT : (t.1.val, t.2.val) = (0 : (k → ordinary k I) × (k → ordinary k I)) :=
    (originalFirstPerturbPolynomialCone_after_vector_read31 M h hP (n + 1) w.1 w.2).trans
      ((congrArg (fun p => hP.after.cone.d p) hW).trans
        (hP.after.cone.sq (x.val, y.val)))
  have ht : t = 0 := Prod.ext (Subtype.ext (congrArg Prod.fst hT))
    (Subtype.ext (congrArg Prod.snd hT))
  have hD : originalFirstPerturbLiteralJetAfterD31 M h hP J n z =
      (M.literalPolyJetReduce31 S h false false J (n + 1) w.1,
        M.literalPolyJetReduce31 S h false false J (n + 1 - 1) w.2) :=
    (congrArg (fun p => originalFirstPerturbLiteralJetAfterD31 M h hP J n p) hz.symm).trans
      (originalFirstPerturbLiteralJetAfterD_reduce31 M h hP J n x y)
  calc
    _ = originalFirstPerturbLiteralJetAfterD31 M h hP J (n + 1)
        (M.literalPolyJetReduce31 S h false false J (n + 1) w.1,
          M.literalPolyJetReduce31 S h false false J (n + 1 - 1) w.2) :=
      congrArg (fun p => originalFirstPerturbLiteralJetAfterD31 M h hP J (n + 1) p) hD
    _ = (M.literalPolyJetReduce31 S h false false J (n + 1 + 1) t.1,
        M.literalPolyJetReduce31 S h false false J (n + 1 + 1 - 1) t.2) :=
      originalFirstPerturbLiteralJetAfterD_reduce31 M h hP J (n + 1) w.1 w.2
    _ = 0 :=
      (congrArg (fun p : polySpace k S (n + 1 + 1) × polySpace k S (n + 1 + 1 - 1) =>
        (M.literalPolyJetReduce31 S h false false J (n + 1 + 1) p.1,
          M.literalPolyJetReduce31 S h false false J (n + 1 + 1 - 1) p.2)) ht).trans
        (Prod.ext (map_zero _) (map_zero _))

#print axioms originalFirstPerturbLiteralJetAfterD_sq31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
