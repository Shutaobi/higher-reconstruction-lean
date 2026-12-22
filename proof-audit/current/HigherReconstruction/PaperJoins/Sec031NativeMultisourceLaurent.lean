import HigherReconstruction.HHAngularCFRaw9

/- Actual raw9 on a single bound MULTI-aerial frame. Natural-period testing
uses exactly the fixed source coefficients, not all colours or palette
labels, and allows every integral shift at every original vertex. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow PolyComparison
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b m : ℕ}
variable (o : Weight.Labels I) (P : Palette k I) (js : Fin (b+1) → Weight.Key I)
  (w : Fin m → E P) (μ : Measure K k b m) (q : Index (profile js) m)

def rawScalar : k :=
  μ.weight (frame q.val.1) * ((Fintype.card (Choices (frame q.val.1) q.val.2):k) *
    Weight.χ k (eulerMove o (profile js) +
      Unsuspend.tensorExponent (frame q.val.1) q.val.2 (exactDegree P js w)))

def rawFlags (v : Vertex b m) : List (Laurent.Hit k I) :=
  (arrival (frame q.val.1) v).map (fun e => (flag (q.val.2 e)).hit k)

def fixedRead (X : Inputs (Vertex b m) k I) : Exterior k I :=
  rawScalar o P js w μ q • Laurent.wedge P (rawFlags (k:=k) js q) (vertices b m) X

theorem read_at_sample :
    fixedRead o P js w μ q (sample o js w) = Unsuspend.term9 o P js w μ q.val.1 q.val.2 := rfl

theorem fixedRead_expr :
    Laurent.Expr P Finset.univ (fixedRead o P js w μ q) := by
  let D := decorate P o (frame q.val.1) q.val.2 (profile js)
  have hu : (vertices b m).Nodup := D.unique
  have hc : (vertices b m).toFinset = Finset.univ := D.complete
  have hv := Laurent.wedge_expr P (rawFlags (k:=k) js q) (vertices b m) hu
  rw [hc] at hv
  exact hv.applyHit (.weight (rawScalar o P js w μ q))

/-- Keep the factor u of every eta IN the unshifted input coefficient.
Otherwise testing z=0 would demand r=-1 at precisely the eta vertices. -/
def bare : Inputs (Vertex b m) k I :=
  Sum.elim (fun i => period k (Weight.eta (js i).s) • Unary.wedge k (letters o (js i)))
    (fun j => (w j).1.val)

def powers : Vertex b m → ℤ := Sum.elim (fun i => (js i).r) (fun j => (w j).2)

theorem sample_is_translate :
    sample o js w = fun v => period k (powers P js w v) • bare o P js w v := by
  funext v
  cases v with
  | inl i =>
    change period k ((js i).r+Weight.eta (js i).s) • Unary.wedge k (letters o (js i)) =
      period k (js i).r • period k (Weight.eta (js i).s) • Unary.wedge k (letters o (js i))
    rw [← mul_smul,periods]
  | inr j => exact P.basic_eq (w j)

/-- The only comparison premise tests NONNEGATIVE Laurent shifts at the
actual unshifted source and ground directions; not a whole Laurent
identity. A second polydifferential read must come independently from the
claimed CF operator product. This lemma itself does not produce it. -/
theorem test_at_original_word
    (g : Inputs (Vertex b m) k I → Exterior k I) (hg : Laurent.Expr P Finset.univ g)
    (nat_test : ∀ z : Vertex b m → ℕ,
      fixedRead o P js w μ q (fun v => period k (z v) • bare o P js w v) =
      g (fun v => period k (z v) • bare o P js w v)) :
    Unsuspend.term9 o P js w μ q.val.1 q.val.2 = g (sample o js w) := by
  rw [← read_at_sample o P js w μ q,sample_is_translate o P js w]
  exact ((fixedRead_expr o P js w μ q).shift (bare o P js w)).extend
    (hg.shift (bare o P js w)) P nat_test (powers P js w)

/-- Only the integer periods move; the same valid decorated arc set and
original q remain bound. In particular the original eta is not removed. -/
def retuneKeys (z : Vertex b m → ℤ) (i : Fin (b+1)) : Weight.Key I :=
  { js i with r := z (.inl i) }

def retuneGround (z : Vertex b m → ℤ) (j : Fin m) : E P := ((w j).1,z (.inr j))

private theorem sample_retuned (z : Vertex b m → ℤ) :
    sample o (retuneKeys js z) (retuneGround P w z) =
      fun v => period k (z v) • bare o P js w v := by
  funext v
  cases v with
  | inl i =>
    change period k (z (.inl i)+Weight.eta (js i).s) • Unary.wedge k (letters o (js i)) =
      period k (z (.inl i)) • period k (Weight.eta (js i).s) • Unary.wedge k (letters o (js i))
    rw [← mul_smul,periods]
  | inr j => exact P.basic_eq ((w j).1,z (.inr j))

/-- Unsuspended corollary of the native body/operator congruence.
HHAngularCFOps.exponent_mod also includes the subsequent BAR suspension;
there is no such final summand in raw9. -/
private theorem tensor_mod (G : Graph b m) (c : Colour b m I) {d d' : Vertex b m → ℤ}
    (h : ∀ v, d v ≡ d' v [ZMOD 2]) :
    Unsuspend.tensorExponent G c d ≡ Unsuspend.tensorExponent G c d' [ZMOD 2] := by
  unfold Unsuspend.tensorExponent
  refine Int.ModEq.sub_right _ (Int.ModEq.add ?_ (sumMod _ _ (operator_mod G c h)))
  exact ((sumMod _ _ (fun i : Fin (b+1) => (h (.inl i)).add_right _)).sub_right _).mul_right _

/-- The unfrozen native raw9 at the new integer powers is exactly the
frozen polydifferential read, with actual signs, frame, flags and word. -/
theorem raw9_retuned (z : Vertex b m → ℤ) :
    Unsuspend.term9 o P (retuneKeys js z) (retuneGround P w z) μ q.val.1 q.val.2 =
      fixedRead o P js w μ q (fun v => period k (z v) • bare o P js w v) := by
  let G := frame q.val.1
  let c := q.val.2
  let dn := exactDegree P (retuneKeys js z) (retuneGround P w z)
  let d := exactDegree P js w
  let eu := eulerMove o (profile js)
  have hh (v : Vertex b m) : dn v ≡ d v [ZMOD 2] :=
    (parity_at P (retuneKeys js z) (retuneGround P w z) v).trans ((parity_at P js w v).symm)
  have ss : Weight.χ k (eu + Unsuspend.tensorExponent G c dn) =
      Weight.χ k (eu + Unsuspend.tensorExponent G c d) :=
    Weight.sign_congr ((tensor_mod G c hh).add_left eu)
  change (μ.weight G * ((Fintype.card (Choices G c):k) *
    Weight.χ k (eu+Unsuspend.tensorExponent G c dn))) • Laurent.wedge P
      (rawFlags (k:=k) js q) (vertices b m) (sample o (retuneKeys js z) (retuneGround P w z)) = _
  simp only [ss,sample_retuned]
  rfl

/-- The true polynomial natural-period test on the same original frame
suffices. The only second read is the independent projected CF (9) action:
no equality of arbitrary input labels and no Laurent/odd oracle. -/
theorem original_term9_natural_periods
    (g : Inputs (Vertex b m) k I → Exterior k I) (hg : Laurent.Expr P Finset.univ g)
    (ht : ∀ n : Vertex b m → ℕ,
      let z : Vertex b m → ℤ := fun v => n v
      Unsuspend.term9 o P (retuneKeys js z) (retuneGround P w z) μ q.val.1 q.val.2 =
        g (sample o (retuneKeys js z) (retuneGround P w z))) :
    Unsuspend.term9 o P js w μ q.val.1 q.val.2 = g (sample o js w) := by
  apply test_at_original_word o P js w μ q g hg
  intro n
  let z : Vertex b m → ℤ := fun v => n v
  have h := ht n
  change Unsuspend.term9 o P (retuneKeys js z) (retuneGround P w z) μ q.val.1 q.val.2 =
    g (sample o (retuneKeys js z) (retuneGround P w z)) at h
  rw [raw9_retuned o P js w μ q z,sample_retuned o P js w z] at h
  exact h

#print axioms raw9_retuned
#print axioms original_term9_natural_periods
#print axioms read_at_sample
#print axioms fixedRead_expr
#print axioms sample_is_translate
#print axioms test_at_original_word
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
end
