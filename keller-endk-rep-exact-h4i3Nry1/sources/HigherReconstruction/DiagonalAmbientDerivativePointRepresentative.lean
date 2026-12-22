import HigherReconstruction.DiagonalAmbientDerivativePoint
import HigherReconstruction.DiagonalAmbientDerivativeWalkLinear
import HigherReconstruction.DiagonalSignedCycles
import HigherReconstruction.DiagonalVectorDatum
import HigherReconstruction.DiagonalWalkPoint

/-! # Restriction of the actual corrected derivative to End(K)

In the proof of manuscript §2.5, the mixed-probe derivative with the
constant correction -∂D agrees on the full one-object subcategory
with the already constructed bar representative. This statement is
at the chain level, before any ambient Hochschild presentation.
-/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open FormalDiagonalHessian FormalDiagonalSubstitution FormalSeriesPartial
  DiagonalPowerBoxes DiagonalOrdinary DiagonalWeights DiagonalMixed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open BarTriangular BarCoderivation BarMarked
open Characteristic.DiagonalBar.Paint

universe u v
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {b : I → P k I} {F : P k I}

set_option maxHeartbeats 1800000
set_option maxRecDepth 6800

section VelocityReads
variable (hb : Splits F b) (j : I) (hj : coordDeriv (R:=k) j F = 0)
local notation "B" => Table.single (ordinaryAlgebra b)
local notation "N" => fullFrame b
local notation "V₀" => Vector.velocity j hb hj
local notation "V₁" => Signed.toWalk N V₀

/-- The projection to the cogenerators, not the entire coderivation. -/
theorem velocity_symbol_read (z : Words k (Index k (∅ : Finset I))) :
    DiagonalBar.symbol V₀ z =
      Vector.unary j (corestrict z) -
        (BarTriangular.counit k (Index k (∅ : Finset I)) z) • Vector.correction b j := by
  rw [DiagonalBar.symbol,LinearMap.comp_apply,Vector.velocity_formula,LinearMap.sub_apply,
    map_sub,Characteristic.Corrected.unary_read,Characteristic.put_read]

private theorem velocity_decoded_term {x y : Unit} {n : ℤ} (w : Walk B x y)
    (e : w.deg+1=n) :
    (V₁.terms w e).val =
      decode k (∅ : Finset I) (DiagonalBar.symbol V₀ (Signed.spell N w)) :=
  (full_decode (V₁.terms w e)).symm.trans
    (congrArg (decode k (∅ : Finset I)) (Signed.toWalk_reads N V₀ w e))

private theorem velocity_term_nil (x : Unit) :
    V₁.terms (.nil x) (n:=1) rfl =
      -(⟨Vector.field j (DiagonalOrdinary.D b),
        Vector.weight j (DiagonalOrdinary.D b) (D_degree b)⟩ : (ordinaryK b).X 1) := by
  apply Subtype.ext
  change (V₁.terms (.nil x) (n:=1) rfl).val = -Vector.field j (DiagonalOrdinary.D b)
  rw [velocity_decoded_term,Signed.spell_nil,velocity_symbol_read,DiagonalBar.core_one,
    map_zero,map_one,one_smul,zero_sub,map_neg,Vector.read_correction]

private theorem velocity_term_one {x y : Unit} {p : ℤ} (a : (ordinaryK b).X p)
    (e : (Walk.cons (L:=B) (z:=y) a (.nil x)).deg+1=p) :
    V₁.terms (Walk.cons (z:=y) a (.nil x)) e =
      (⟨Vector.field j a.val,Vector.weight j a.val a.property⟩ : (ordinaryK b).X p) := by
  apply Subtype.ext
  change (V₁.terms (Walk.cons (z:=y) a (.nil x)) e).val = Vector.field j a.val
  rw [velocity_decoded_term,Signed.spell_cons,Signed.spell_nil,mul_one,velocity_symbol_read,
    Characteristic.cogenerator,BarTriangular.counit_letter,zero_smul,sub_zero,
    Vector.read_unary,full_decode]

private theorem spell_arity_bound {x y : Unit} (w : Walk B x y) :
    Signed.spell N w ∈ AtLeast k (Index k (∅ : Finset I)) w.arity := by
  induction w with
  | nil =>
    rw [Walk.arity_nil,Signed.spell_nil]
    exact atLeast_zero _
  | cons a w ih =>
    rw [Walk.arity_cons,Signed.spell_cons,Nat.add_comm w.arity 1]
    exact atLeast_mul (atLeast_letter _) ih

private theorem velocity_term_many {x y : Unit} {n : ℤ} (w : Walk B x y)
    (e : w.deg+1=n) (h : 2 ≤ w.arity) :
    V₁.terms w e = 0 := by
  have hc : BarTriangular.counit k (Index k (∅ : Finset I)) (Signed.spell N w) = 0 := by
    cases w with
    | nil => rw [Walk.arity_nil] at h; omega
    | cons a w => rw [Signed.spell_cons,map_mul,BarTriangular.counit_letter,zero_mul]
  apply Subtype.ext
  change (V₁.terms w e).val = 0
  rw [velocity_decoded_term,velocity_symbol_read,
    corestrict_atLeast_two (atLeast_mono (spell_arity_bound w) h),hc,
    map_zero,zero_smul,sub_zero,map_zero]
end VelocityReads

namespace FirstJet.Chart
variable {T : Finset I} (C : Chart T b) (j : I) (hj : coordDeriv (R:=k) j C.F = 0)
local notation "B" => Table.single (ordinaryAlgebra b)
local notation "P₀" => (fun x : C.geometry.Obj => x.val)
local notation "A" => (Z2.chartCorrectedCycle P₀ j hj)
local notation "W" => (Signed.toWalk (fullFrame b) (Vector.velocity j C.hb hj))

/-- Every homogeneous input word gives the same actual arrow at K.
The two short cases use the same ordinaryIso as the literal inclusion;
all longer coefficients vanish on both sides. -/
theorem velocity_fits_actual_point :
    Table.Walk.Fits C.wholeIn W.terms A.terms := by
  intro x y n w e
  cases w with
  | nil =>
    have hn : (1 : ℤ) = n := by simpa only [Walk.deg_nil,zero_add] using e
    subst n
    change C.wholeIn.push _ _ 1 (W.terms (.nil _) (n:=1) rfl) =
      Z2.chartCorrectedTerms P₀ j (.nil _) (n:=1) rfl
    rw [velocity_term_nil,map_neg,Z2.chartCorrectedTerms_nil]
    exact congrArg Neg.neg (point_correction_agrees C.hb j).symm
  | @cons y z p a w =>
    cases w with
    | nil =>
      have hn : p = n := by rw [Walk.deg_cons,Walk.deg_nil] at e; omega
      subst n
      change C.wholeIn.push _ _ p (W.terms (Walk.cons a (.nil _)) e) =
        Z2.chartCorrectedTerms P₀ j
          (Walk.cons (C.wholeIn.push _ _ p a) (.nil _)) (n:=p)
          (by rw [Walk.deg_cons,Walk.deg_nil]; omega)
      rw [velocity_term_one,Z2.chartCorrectedTerms_one]
      exact (point_derivative_agrees C.hb j p a).symm
    | cons d w =>
      let v := Walk.cons a (Walk.cons d w)
      change C.wholeIn.push _ _ n (W.terms v e) =
        Z2.chartCorrectedTerms P₀ j (v.map C.wholeIn) (n:=n)
          (by rw [Walk.deg_map,e])
      have hv : 2 ≤ v.arity := by
        dsimp only [v]
        rw [Walk.arity_cons,Walk.arity_cons]
        omega
      have hm : 2 ≤ (v.map C.wholeIn).arity := by
        dsimp only [v]
        rw [Walk.map_cons,Walk.map_cons,Walk.arity_cons,Walk.arity_cons]
        omega
      rw [velocity_term_many C.hb j hj v e hv,map_zero,
        Z2.chartCorrectedTerms_many P₀ j _ _ hm]

/-- This is equality of the original representatives on End(K),
not a hypothesis of class compatibility or an ambient isomorphism. -/
theorem ambient_derivative_restrict_eq_velocity :
    Table.Walk.Cycle.restrict C.whole_total A = W := by
  apply Signed.ext (p:=0)
  funext x y n w e
  exact (C.whole_total x y n).injective
    ((Table.Walk.Cycle.restrict_eq C.whole_total A w e).trans
      (velocity_fits_actual_point C j hj w e).symm)

#print axioms velocity_fits_actual_point
#print axioms ambient_derivative_restrict_eq_velocity
end FirstJet.Chart
#print axioms velocity_symbol_read
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
