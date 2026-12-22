import HigherReconstruction.DiagonalActionArrow

/-! # The characteristic map is multiplicative for the actual products -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalAction
variable {n : ℤ}

variable {m t : ℤ}

variable (W : Resolution (diagonalModule hb))


theorem characteristic_mul (f : HH hb W n) (g : HH hb W m) :
    characteristic hb W (n+m) (mult f g) =
      hmul b (n:=n) (m:=m) (characteristic hb W n f) (characteristic hb W m g) := by
  let u := reduceCycle (constantMap k I) (bUnit hb)
  obtain ⟨x,hx⟩ : ∃ x, cls (flatB b) n x = act W (X := ()) u n f :=
    (exacts (flatB b) n).mkQ_surjective _
  obtain ⟨y,hy⟩ : ∃ y, cls (flatB b) m y = act W (X := ()) u m g :=
    (exacts (flatB b) m).mkQ_surjective _
  have h := act_mult W (X := ()) u (arrow (b:=b) (onCycles (unbase b) m y)) x f g hx.symm
    (by unfold u;rw [arrow_one];exact hy.symm)
  change onH (unbase b) (n+m) (act W (X:=()) u (n+m) (mult f g)) =
    hmul b (n:=n) (m:=m) (onH (unbase b) n (act W (X:=()) u n f))
      (onH (unbase b) m (act W (X:=()) u m g))
  rw [h,← hx,← hy,onH_cls,onH_cls,hmul_cls]
  let z := byArrow (Q := (absoluteAlgebra b).source) (X := ()) (M := diagonalModule hb)
    (n:=n) (m:=m) (t:=n+m) rfl x (arrow (b:=b) (onCycles (unbase b) m y))
  exact (onH_cls (n:=n+m) (unbase b) z).trans
    (congrArg (cls (ordinaryK b) (n+m)) (arrow_product hb x (onCycles (unbase b) m y)))

theorem characteristic_one :
    characteristic hb W 0 (idClass W.J) =
      cls (ordinaryK b) 0 ⟨unitB b,ordinary_d_unit b⟩ := by
  have h : act W (X := ()) (reduceCycle (constantMap k I) (bUnit hb)) 0 (idClass W.J) =
      cls (flatB b) 0 (reduceCycle (constantMap k I) (bUnit hb)) := by
    apply (onH_bij (W.unit.atObj ()) (W.iso ()) 0).1
    rw [act_spec]
    rfl
  exact congrArg (onH (unbase b) 0) h

#print axioms characteristic_mul
#print axioms characteristic_one
end
end HigherReconstruction.DiagonalOrdinary
