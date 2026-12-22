import HigherReconstruction.DiagonalBRTVFoldPointHighSlots31
import HigherReconstruction.DiagonalBRTVFoldReducedPeriodicExact31

/-! High-cardinality row slots over the actual hypersurface R. A lift of
these rows may be chosen with the low coordinates literally zero, so
the checked high-slot behaviour of the original Fold d₀/d₁ descends. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary DiagonalExterior
open DiagonalMixed ExteriorFiniteBasis DiagonalWeights
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (hb : Splits F b)

def foldPointReducedHigh31 (n q : ℤ) (x : Fold.Row (point hb) n → R) : Prop :=
  ∀ i : Fold.Row (point hb) n, len I i.val < q → x i = 0

theorem foldPointReducedHigh31_lift (n q : ℤ) (y : Fold.Row (point hb) n → R)
    (hy : foldPointReducedHigh31 hb n q y) :
    ∃ x : (point hb).obj.part n, foldPartReduce31 s (point hb) n x = y ∧ pointHighSlots31 q x.val := by
  let z : Fold.Row (point hb) n → P k I := fun i =>
    if len I i.val < q then 0 else (s.onto (y i)).choose
  obtain ⟨x,hx⟩ := Fold.surjective (point hb) n z
  refine ⟨x, ?_, (foldPointHigh31_iff hb n q x).mpr ?_⟩
  · funext i
    change s.π (Fold.read (point hb) n x i) = y i
    rw [congrFun hx i]
    by_cases hi : len I i.val < q
    · rw [show z i=0 from if_pos hi, map_zero, hy i hi]
    · rw [show z i=(s.onto (y i)).choose from if_neg hi]
      exact (s.onto (y i)).choose_spec
  · intro i hi
    rw [congrFun hx i]
    exact if_pos hi

private theorem foldPointReducedHigh31_read (n q : ℤ) (x : (point hb).obj.part n)
    (hx : pointHighSlots31 q x.val) :
    foldPointReducedHigh31 hb n q (foldPartReduce31 s (point hb) n x) := by
  intro i hi
  change s.π (Fold.read (point hb) n x i) = 0
  rw [(foldPointHigh31_iff hb n q x).mp hx i hi, map_zero]

theorem foldPointReducedHigh31_d₁ (q : ℤ) (x : Fold.Row (point hb) (-1) → R)
    (hx : foldPointReducedHigh31 hb (-1) q x) :
    foldPointReducedHigh31 hb 0 (q-1) (foldReducedDOne31 s (point hb) x) := by
  obtain ⟨a,rfl,ha⟩ := foldPointReducedHigh31_lift s hb (-1) q x hx
  unfold foldReducedDOne31
  rw [foldPartReducedMap31_read s (point hb)]
  exact foldPointReducedHigh31_read s hb 0 (q-1) _ (foldPointHigh31_d₁ hb q a ha)

theorem foldPointReducedHigh31_d₀ (q : ℤ) (x : Fold.Row (point hb) 0 → R)
    (hx : foldPointReducedHigh31 hb 0 q x) :
    foldPointReducedHigh31 hb (-1) (q-1) (foldReducedDZero31 s (point hb) x) := by
  obtain ⟨a,rfl,ha⟩ := foldPointReducedHigh31_lift s hb 0 q x hx
  unfold foldReducedDZero31
  rw [foldPartReducedMap31_read s (point hb)]
  exact foldPointReducedHigh31_read s hb (-1) (q-1) _ (foldPointHigh31_d₀ hb q a ha)

#print axioms foldPointReducedHigh31_lift
#print axioms foldPointReducedHigh31_d₁
#print axioms foldPointReducedHigh31_d₀
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
