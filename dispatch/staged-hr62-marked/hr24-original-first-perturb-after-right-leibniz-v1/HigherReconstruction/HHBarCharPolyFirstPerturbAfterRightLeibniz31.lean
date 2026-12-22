import HigherReconstruction.HHBarCharPolyFirstPerturbConeVectorRead31

/-! The literal after cone satisfies the graded right differential law on
its two polynomial representatives. This uses the original cone Leibniz law;
no polynomial differential or dg cell is bundled. -/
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

/-- The shifted second coordinate has the same right action, and the sign
of the pair's dg right correction is the sign of its total degree n. -/
theorem originalFirstPerturbPolynomialCone_after_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n m : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1))
    (c : polySpace k S m) :
    let z := (originalFirstPerturbPolynomialUpper31 M h N n x,
      originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x +
        originalFirstPerturbPolynomialLower31 M h N n y)
    let dc := (M.morphisms false false S h).d m c
    let r := (pmul S rfl x c, pmul S (show (n - 1) + m = n + m - 1 by omega) y c)
    (originalFirstPerturbPolynomialUpper31 M h N (n + m) r.1,
      originalFirstPerturbPolynomialAttach31 M h (n + m) hP.2.1 r.1 +
        originalFirstPerturbPolynomialLower31 M h N (n + m) r.2) =
    (pmul S (show (n + 1) + m = n + m + 1 by omega) z.1 c,
      pmul S (show (n + 1 - 1) + m = n + m + 1 - 1 by omega) z.2 c) +
    HigherReconstruction.Characteristic.Envelope.sign n
      (pmul S (show n + (m + 1) = n + m + 1 by omega) x dc,
        pmul S (show (n - 1) + (m + 1) = n + m + 1 - 1 by omega) y dc) := by
  intro z dc r
  let read : (polySpace k S (n + m + 1) × polySpace k S (n + m + 1 - 1)) →
      (k → ordinary k I) × (k → ordinary k I) := fun p => (p.1.val, p.2.val)
  have hinj : Function.Injective read := by
    intro p q hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq))
      (Subtype.ext (congrArg Prod.snd hpq))
  apply hinj
  have hmem : (x.val, y.val) ∈ hP.after.cone.gr n := ⟨x.property, y.property⟩
  have hL := hP.after.cone.leibniz (n := n) hmem c.val
  change hP.after.cone.d (x.val * c.val, y.val * c.val) =
    ((hP.after.cone.d (x.val, y.val)).1 * c.val, (hP.after.cone.d (x.val, y.val)).2 * c.val) +
    HigherReconstruction.Characteristic.Envelope.sign n
      (x.val * dc.val, y.val * dc.val) at hL
  have hz : (z.1.val, z.2.val) = hP.after.cone.d (x.val, y.val) :=
    originalFirstPerturbPolynomialCone_after_vector_read31 M h hP n x y
  have hr : (r.1.val, r.2.val) = (x.val * c.val, y.val * c.val) := rfl
  calc
    _ = hP.after.cone.d (r.1.val, r.2.val) :=
      originalFirstPerturbPolynomialCone_after_vector_read31 M h hP (n + m) r.1 r.2
    _ = hP.after.cone.d (x.val * c.val, y.val * c.val) :=
      congrArg (fun p => hP.after.cone.d p) hr
    _ = _ := hL
    _ = (z.1.val * c.val, z.2.val * c.val) +
        HigherReconstruction.Characteristic.Envelope.sign n (x.val * dc.val, y.val * dc.val) :=
      congrArg (fun p : (k → ordinary k I) × (k → ordinary k I) =>
        (p.1 * c.val, p.2 * c.val) +
          HigherReconstruction.Characteristic.Envelope.sign n (x.val * dc.val, y.val * dc.val))
        hz.symm
    _ = _ := by
      unfold HigherReconstruction.Characteristic.Envelope.sign
      split <;> rfl

#print axioms originalFirstPerturbPolynomialCone_after_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
