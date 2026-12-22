import HigherReconstruction.DiagonalAngularCFScalarHit
import HigherReconstruction.DiagonalAngularCFPolynomialSource
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.Coefficients
open HigherReconstruction.Characteristic.K.HExt HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Motion.Stokes.Configuration
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.BarCoderivation
open scoped Classical
open Laurent
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000
universe z'
variable {k h I : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] [CharZero k] [CharZero h]
variable {K : Type z'} [Field K] [LinearOrder K] {b m : ℕ}
variable (P : Palette k I) (Q : Palette h I) (f : k →+* h)

omit [Fintype I] [DecidableEq I] [CharZero k] [CharZero h] in
theorem hit_flag (x : Option I) : hit (I:=I) f ((flag x).hit k) = (flag x).hit h := by cases x <;> rfl

def value (A : Star.Analytic K k) (o : Weight.Labels I) (j : Fin (b+1) → Weight.Key I)
    (d : Vertex b m → ℤ) (G : Graph b m) (c : Colour b m I) (x : Inputs (Vertex b m) k I) :
    Exterior k I :=
  ((A.volumes b m).weight G * ((Fintype.card (Choices G c):k) *
    Weight.χ k (eulerMove o (profile j) + exponent G c d))) •
      Laurent.wedge P (fun t => (arrival G t).map fun e => (flag (c e)).hit k) (vertices b m) x

omit [Fintype I] [DecidableEq I] [CharZero k] [CharZero h] in
theorem map_χ (n : ℤ) : f (Weight.χ k n) = Weight.χ h n := by
  unfold Weight.χ
  split <;> simp

theorem value_map (A : Star.Analytic K k) (o : Weight.Labels I)
    (j : Fin (b+1) → Weight.Key I) (d : Vertex b m → ℤ) (G : Graph b m) (c : Colour b m I)
    (x : Inputs (Vertex b m) k I) :
    map (I:=I) f (value P A o j d G c x) =
      value Q (A.changeScalar f) o j d G c (map (I:=I) f ∘ x) := by
  rw [value,value,scalar_smul,wedge_map P Q,A.change_weight]
  simp only [map_mul,map_natCast,map_χ,List.map_map,Function.comp_def,hit_flag]

/-- Each actual keyed tensor over the extended coefficients is the
image of the corresponding real-form monomial sample. The real word
used for a complex ground basis vector uses the very same exterior
monomial, not a separately picked potentially differently ordered
basis. Signs read the same fixed integer degrees on both sides. -/
def liftSample (o : Weight.Labels I) (j : Fin (b+1) → Weight.Key I) (w : Fin m → E Q) :
    Inputs (Vertex b m) k I :=
  Sum.elim (aerialInput o k ∘ j) (fun i => period k (w i).2 • Unary.wedge k (Q.repr (w i).1))

omit [CharZero k] in
theorem lift_eq (o : Weight.Labels I) (j : Fin (b+1) → Weight.Key I) (w : Fin m → E Q) :
    map (I:=I) f ∘ liftSample Q o j w = sample o j w := by
  funext p
  cases p with
  | inl i => simp [Function.comp_def,liftSample,sample,aerialInput,period_smul,wedge_eq]
  | inr i =>
    change map (I:=I) f (period k (w i).2 • Unary.wedge k (Q.repr (w i).1)) = Q.basic (w i)
    rw [period_smul,wedge_eq,Q.word_eq,Q.basic_eq]
    rfl

theorem tensor_from_base (A : Star.Analytic K k) (o : Weight.Labels I)
    (j : Fin (b+1) → Weight.Key I) (G : Graph b m) (c : Colour b m I) (w : Fin m → E Q) :
    Cubic.tensor Q o j w ((A.changeScalar f).volumes b m) G c =
      map (I:=I) f (value P A o j (exactDegree Q j w) G c (liftSample Q o j w)) := by
  rw [value_map P Q f,lift_eq]
  rfl

theorem finite_sum_from_base {T : Type} (H : Finset T) (A : Star.Analytic K k) (o : Weight.Labels I)
    (j : Fin (b+1) → Weight.Key I) (g : T → Graph b m) (c : T → Colour b m I) (w : Fin m → E Q) :
    (∑ a ∈ H, Cubic.tensor Q o j w ((A.changeScalar f).volumes b m) (g a) (c a)) =
      map (I:=I) f (∑ a ∈ H, value P A o j (exactDegree Q j w) (g a) (c a) (liftSample Q o j w)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun a _ => tensor_from_base P Q f A o j _ _ w)

omit [CharZero k] [CharZero h] in
theorem admissible_sample (o : Weight.Labels I)
    (j : Fin (b+1) → Weight.Key I) (w : Fin m → E Q)
    (hj : ∀ i, 0 ≤ (j i).r) (hw : ∀ i, 0 ≤ (w i).2) (v : Vertex b m) :
    ∃ z : PolynomialSource.Carrier k I, PolynomialSource.enter k I z = liftSample Q o j w v := by
  cases v with
  | inl i =>
    let n := (j i).r + Weight.eta (j i).s
    have hh : 0 ≤ n := by
      have e := hj i
      have q : 0 ≤ Weight.eta (j i).s := by unfold Weight.eta; split <;> omega
      omega
    refine ⟨PolynomialSource.monomial k I n.toNat (letters o (j i)),?_⟩
    rw [PolynomialSource.enter_monomial,Int.toNat_of_nonneg hh]
    rfl
  | inr i =>
    refine ⟨PolynomialSource.monomial k I (w i).2.toNat (Q.repr (w i).1),?_⟩
    rw [PolynomialSource.enter_monomial,Int.toNat_of_nonneg (hw i)]
    rfl

#print axioms admissible_sample
#print axioms value_map
#print axioms tensor_from_base
#print axioms finite_sum_from_base
end HigherReconstruction.ContactFormal.HKR.CF.Coefficients
end


