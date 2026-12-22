import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! The degree-zero return defect on the actual finite Fold roster.
This is a coefficient read of the two given legs and the literal
identity. No homotopy or extra coefficients are chosen. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Table.Suffix
universe u v
variable {k : Type u} {I : Type v} [Field k] {L : Subfield k}
  {F : MvPowerSeries I k} {Q : Label F} {G : ℤ → Label F} {n : ℤ}
local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype

open scoped Classical in
theorem literalFoldReturnDefect_of_coefficientReads21
    (C : Fold (literal ψ F).dg G Q n)
    (x : ∀ i : C.R.I, Matrix (G (C.R.level i)).down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (p : ∀ i : C.R.I, Matrix Q.down.size.idx (G (C.R.level i)).down.size.idx (MvPowerSeries I L))
    (hx : ∀ i, (x i).map g = raw ψ (C.ex i))
    (hp : ∀ i, (p i).map g = raw ψ (C.ep i)) :
    ((∑ i : C.R.I, p i * x i) - 1).map g =
      raw ψ (q:=Q) (r:=Q) (n:=0)
        ((∑ i : C.R.I, (literal ψ F).dg.m (neg_add_cancel n) (C.ep i) (C.ex i)) -
          (literal ψ F).dg.id Q) := by
  let U : C.R.I → ((literal ψ F).dg.hom Q Q).X 0 :=
    fun i => (literal ψ F).dg.m (neg_add_cancel n) (C.ep i) (C.ex i)
  let r : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) →+
      Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k) :=
    { toFun := fun x => x.map g
      map_zero' := Matrix.ext fun _ _ => map_zero g
      map_add' := fun x y => Matrix.ext fun a b => map_add g (x a b) (y a b) }
  let t : ((literal ψ F).dg.hom Q Q).X 0 →+
      Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k) :=
    { toFun := raw ψ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : (∑ i : C.R.I, r (p i * x i)) = ∑ i : C.R.I, t (U i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (p i * x i).map g = raw ψ ((literal ψ F).dg.m (neg_add_cancel n) (C.ep i) (C.ex i))
    rw [entry_mul]
    exact LiteralTreeCoefficientFactor21.mapProduct_read21 (hp i) (hx i)
  have hu : r 1 = t ((literal ψ F).dg.id Q) := by
    change (1 : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L)).map g =
      raw ψ ((literal ψ F).dg.id Q)
    rw [entry_id]
    ext a b : 1
    change g ((1 : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L)) a b) =
      (1 : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k)) a b
    by_cases e : a=b <;> simp [Matrix.one_apply,e]
  change r ((∑ i : C.R.I, p i * x i) - 1) = t ((∑ i : C.R.I, U i) - (literal ψ F).dg.id Q)
  simp only [map_sub,map_sum]
  exact congrArg₂ (· - ·) hs hu

#print axioms literalFoldReturnDefect_of_coefficientReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
