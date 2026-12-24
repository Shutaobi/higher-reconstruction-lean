import HigherReconstruction.PaperJoins.Sec031OriginalAllCFOnMixedGroundAsActualFiniteEvenGridVector
import HigherReconstruction.PaperJoins.Sec031RealPBWNestedCutEvaluationsViaOneFinitePolynomialVector
import HigherReconstruction.PaperJoins.Sec031AllPositiveNativeOriginalComponentsHaveRealGroundDegreeBound
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow






section nativeFullPoly
variable {J S : Type}

/-- One polynomial vector, hence one finite set of PBW labels, serves
for ALL integral values of the ground parameters. -/
def actualPolynomialPBWFamily31 (k : Type) [Field k] (F : (J→ℤ)→(S→₀k)) : Prop :=
  ∃p:S→₀MvPolynomial J k, ∀b:J→ℤ,
    F b=physicalPBWCoefficientChange31 (MvPolynomial.eval (fun i=>(b i:k)/2)) p

/-- Transport any property of a *whole* dependent tuple. This is elaborated before
the two very large original cochain definitions are inserted. -/
private theorem original_list_to_full_tuple31 {V : Type} (Q : (Σm : ℕ,Fin m→V)→Prop)
    (onList : ∀w : List V, Q (List.equivSigmaTuple w)) (m : ℕ) (v : Fin m→V) :
    Q ⟨m,v⟩ := by
  let y : Σ m : ℕ, Fin m→V := ⟨m,v⟩
  have id' := (List.equivSigmaTuple (α:=V)).apply_symm_apply y
  exact Eq.mp (congrArg Q id') (onList (List.equivSigmaTuple.symm y))

private def truePositiveOriginalGridPredicate31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (X : Fin n→Weight.Key I) (a : Σ m : ℕ,Fin m→E P) : Prop :=
  normalReadClifford31 P.g (physicalOddCF31 A o P (List.ofFn X)) (List.ofFn a.2)=
    original_grid_vector_extension31 (2*(n-1)+a.1) (fun t=>HigherReconstruction.Characteristic.Unfold.forget
      (Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((a.2 i).1,t i))))
      (fun i=>((a.2 i).2:k)/2)

set_option maxHeartbeats 600000 in
private theorem original_grid_coordinate_native_poly31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) (w : List (E P)) (a : P.S) :
    ∃p : MvPolynomial (Fin w.length) k,
      p.totalDegree≤2*(n-1)+w.length ∧ ∀t : Fin w.length→ℤ,
      Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((w.get i).1,t i))
        (a,(∑ i,(X i).r)+∑ i,t i)=MvPolynomial.eval (fun i=>(t i:k)) p := by
  have H := NativeLaurentRead31.original_all_positive_invariant_component_ground_polynomial31
    (k:=k) (I:=I) (K:=K) o P A X hn w (a,∑i,(X i).r)
  dsimp only [Prod.fst,Prod.snd] at H
  exact H

set_option maxHeartbeats 650000 in
private theorem original_grid_predicate_on_lists31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) (w : List (E P)) :
    truePositiveOriginalGridPredicate31 A o P X (List.equivSigmaTuple w) := by
  have H := actual_odd_CF_normalized_vector_equals_canonical_even_grid31 (k:=k) (I:=I) (K:=K)
    A o P hn X w (original_grid_coordinate_native_poly31 A o P hn X w)
  unfold truePositiveOriginalGridPredicate31
  change normalReadClifford31 P.g (physicalOddCF31 A o P (List.ofFn X)) (List.ofFn w.get)=_
  rw [List.ofFn_get]
  exact H

/-- On the original finite tuple, with no per-index dependent transport. -/
theorem actual_original_positive_vector_on_ground_tuple31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n m : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) (v : Fin m→E P) :
    normalReadClifford31 P.g (physicalOddCF31 A o P (List.ofFn X)) (List.ofFn v)=
      original_grid_vector_extension31 (2*(n-1)+m) (fun t=>HigherReconstruction.Characteristic.Unfold.forget
        (Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((v i).1,t i))))
        (fun i=>((v i).2:k)/2) := by
  exact original_list_to_full_tuple31 (truePositiveOriginalGridPredicate31 A o P X)
    (original_grid_predicate_on_lists31 A o P hn X) m v

/-- This ONE vector realizes the same positive CF row on all integral
words in any polynomial family of arbitrary original periods. The only
supplied data are period functions (raw parameter coordinates, sums at
a merge plus the prescribed source Fourier shift, etc.). -/
theorem actual_positive_odd_row_regular_on_all_polynomial_period_families31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n m : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) (x : Fin m→P.S)
    (v : Fin m→(J→ℤ)→ℤ) (z : Fin m→MvPolynomial J k)
    (hz : ∀ b:J→ℤ,∀i,MvPolynomial.eval (fun j=>(b j:k)/2) (z i)=(v i b:k)/2) :
    actualPolynomialPBWFamily31 k (fun b => normalReadClifford31 P.g (physicalOddCF31 A o P (List.ofFn X))
      (List.ofFn fun i=>(x i,v i b))) := by
  let F (t : Fin m→ℤ) := HigherReconstruction.Characteristic.Unfold.forget
    (Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>(x i,t i)))
  refine ⟨actualPBWGridPolynomialCarrier31 (2*(n-1)+m) F z,?_⟩
  intro b
  rw [actual_grid_polynomial_vector_evaluates_as_original31]
  simpa only [hz] using actual_original_positive_vector_on_ground_tuple31 A o P hn X (fun i=>(x i,v i b))

#print axioms actual_positive_odd_row_regular_on_all_polynomial_period_families31
end nativeFullPoly
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
