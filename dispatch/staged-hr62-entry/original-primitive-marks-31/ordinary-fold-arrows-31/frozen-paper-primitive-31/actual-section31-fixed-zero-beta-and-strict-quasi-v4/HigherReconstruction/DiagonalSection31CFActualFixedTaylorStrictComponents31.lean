import HigherReconstruction.DiagonalSection31CFActualOddTargetLinked31
import HigherReconstruction.OddRoofDRRecognition

/-! Both actual strict all-tail maps carry their specified quotient
representatives. This uses DR's same named simplicial input, without
an independent odd nonlinear DR hypothesis. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open Stage.Shift.DR
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {o : Labels I} {W : ℕ}

abbrev FixedTaylorRight31 (P : Palette k I) (W : ℕ) := {f : Arrays P // MC P .fixed (W:ℤ) f}

def fixedTaylorTargetEq31 (P : Palette k I) (W : ℕ) : Setoid (FixedTaylorRight31 P W) where
  r a b := Relation.EqvGen (Edge P .fixed (W:ℤ)) a.val b.val
  iseqv := ⟨fun _ => .refl _,fun e => .symm _ _ e,fun h e => .trans _ _ _ h e⟩

theorem fixedTaylorTargetLinked31 (x y : FixedTaylorRight31 P W) :
    (fixedTaylorTargetEq31 P W).r x y ↔ (arrays P .fixed (W:ℤ)).Linked x y :=
  ⟨fun h => Stage.Shift.DR.rise h x.property y.property,fun h => Stage.Shift.DR.drop h⟩

theorem fixedTaylorOddClasses31 (dr : SimplicialInput k I) :
    ∃ D : Quotient (fixedTaylorTargetEq31 P W) ≃ Quotient (oddTaylorTargetEq31 P W),
      ∀ x : FixedTaylorRight31 P W,
        D (Quotient.mk _ x) = Quotient.mk _ (straight (inclusion_DR P (W:ℤ)) x) := by
  let h := inclusion_DR P (W:ℤ)
  obtain ⟨R⟩ := dr (InstanceOf.linear P .fixed .odd (W:ℤ) LinearMap.id h
    (fun r _ => Stage.strict_quasi (h.linear r)))
  exact Sketch.induced R (fixedTaylorTargetEq31 P W) (oddTaylorTargetEq31 P W)
    fixedTaylorTargetLinked31 oddTaylorTargetLinked31

theorem fixedTaylorEvenClasses31 (dr : SimplicialInput k I) :
    ∃ D : Quotient (fixedTaylorTargetEq31 P W) ≃ Quotient (targetEq P W),
      ∀ x : FixedTaylorRight31 P W,
        D (Quotient.mk _ x) = Quotient.mk _ (straight (literal_DR P (W:ℤ)) x) := by
  let h := literal_DR P (W:ℤ)
  obtain ⟨R⟩ := dr (InstanceOf.linear P .fixed .even (W:ℤ) (HigherReconstruction.OddRoof.Taylor.restrict P) h
    (fun r _ => Stage.strict_quasi (h.linear r)))
  exact Sketch.induced R (fixedTaylorTargetEq31 P W) (targetEq P W)
    fixedTaylorTargetLinked31 target_iff

#print axioms fixedTaylorTargetLinked31
#print axioms fixedTaylorOddClasses31
#print axioms fixedTaylorEvenClasses31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid
