import HigherReconstruction.PaperJoins.Sec031ActualRaw9PolynomialDegreeByOriginalEdges
import HigherReconstruction.PaperJoins.Sec031TrueOriginalPeeledPBWCoordinateIsMovingRawTag
import HigherReconstruction.HHAngularCFApplication
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open MvPolynomial
open scoped Classical BigOperators
variable {k J B : Type} [Field k] [Fintype J]

/-- Substitute actual affine linear polynomials by literally evaluating
every finite support monomial. This also permits the aerial variables
to become constants while retaining all ground variables. -/
def degreeOneSubst31 (p : MvPolynomial J k) (f : J → MvPolynomial B k) : MvPolynomial B k :=
  ∑ e ∈ p.support, C (p.coeff e) * ∏ i, (f i)^(e i)

theorem degreeOneSubst_bound31 (p : MvPolynomial J k) (f : J → MvPolynomial B k)
    (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (degreeOneSubst31 p f).totalDegree ≤ p.totalDegree := by
  unfold degreeOneSubst31
  apply totalDegree_finsetSum_le
  intro e he
  calc
    _ ≤ (C (p.coeff e) : MvPolynomial B k).totalDegree +
        (∏ i,(f i)^(e i)).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i,e i := by
      rw [totalDegree_C,zero_add]
      refine (totalDegree_finset_prod _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      exact (totalDegree_pow _ _).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e i) (hf i))
    _ = e.sum (fun _ n => n) := by rw [Finsupp.sum_fintype]; intros; rfl
    _ ≤ p.totalDegree := le_totalDegree he

theorem degreeOneSubst_eval31 (p : MvPolynomial J k) (f : J → MvPolynomial B k)
    (v : B → k) : eval v (degreeOneSubst31 p f) =
      eval (fun i => eval v (f i)) p := by
  unfold degreeOneSubst31
  conv_rhs => rw [MvPolynomial.eval_eq']
  simp only [map_sum,map_mul,map_prod,map_pow,eval_C]
end HigherReconstruction.ContactFormal.HKR.CF.Laurent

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
open MvPolynomial
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b m : ℕ}

private def fixedSources (js : Fin (b+1) → Weight.Key I) :
    Vertex b m → MvPolynomial (Fin m) k :=
  Sum.elim (fun i => C ((js i).r:k)) X

omit [CharZero k] [Fintype I] [DecidableEq I] in
private theorem fixedSources_bound (js : Fin (b+1) → Weight.Key I)
    (i : Vertex b m) : (fixedSources (k:=k) (m:=m) js i).totalDegree ≤ 1 := by
  cases i with
  | inl i =>
    change (C ((js i).r:k) : MvPolynomial (Fin m) k).totalDegree ≤ 1
    rw [totalDegree_C]
    exact Nat.zero_le _
  | inr i =>
    change (X i : MvPolynomial (Fin m) k).totalDegree ≤ 1
    rw [totalDegree_X]

/-- ORIGINAL graph sum9, all labelled graphs and all actual colors,
with fixed source keys and free integer periods at the SAME ground
exterior labels.  This is directly the needed moving-tag coefficient
polynomial for the native half-grid interpolation. -/
theorem originalRaw9SummedGroundPolynomial31 (o : Weight.Labels I) (P : Palette k I)
    (A : Star.Analytic K k) (js : Fin (b+1) → Weight.Key I)
    (w : Fin m → E P) (z : E P) :
    ∃ p : MvPolynomial (Fin m) k,
      p.totalDegree ≤ 2*(b+1)+m-2 ∧
      ∀ t : Fin m → ℤ,
        (P.basic.repr (Unsuspend.sum9 o P js (fun i => ((w i).1,t i))
          (A.volumes b m))) (z.1,z.2+∑ i,t i) =
          MvPolynomial.eval (fun i => (t i:k)) p := by
  let r : ℤ := ∑ i,(js i).r
  let L := P.basic.coord (z.1,z.2-r)
  choose p hp using fun q : Index (profile js) m =>
    originalRaw9PolynomialBound31 o P js w (A.volumes b m) q L
  let q (i : Index (profile js) m) :=
    degreeOneSubst31 (p i) (fixedSources (k:=k) (m:=m) js)
  have deg (i : Index (profile js) m) : (q i).totalDegree ≤ 2*(b+1)+m-2 :=
    (degreeOneSubst_bound31 _ _ (fixedSources_bound js)).trans (hp i).1
  refine ⟨∑ i,q i,totalDegree_finsetSum_le (fun i _ => deg i),?_⟩
  intro t
  let v : Vertex b m → ℤ := Sum.elim (fun i => (js i).r) t
  have hr : retuneKeys js v = js := by
    funext i
    change {js i with r := (js i).r} = js i
    cases js i
    rfl
  have hv : degreeSum Finset.univ v = r+∑ i,t i := by
    simp [degreeSum,v,r,Fintype.sum_sum_type]
  have eq (i : Index (profile js) m) : MvPolynomial.eval (fun i => (t i:k)) (q i) =
      atZ v (p i) := by
    dsimp only [q]
    rw [degreeOneSubst_eval31]
    unfold atZ
    have assign : (fun u : Vertex b m => MvPolynomial.eval (fun i => (t i:k)) (fixedSources js u)) =
        (fun u => (v u:k)) := by
      funext u
      cases u <;> simp [fixedSources,v]
    exact congrArg (fun a : Vertex b m → k => MvPolynomial.eval a (p i)) assign
  unfold Unsuspend.sum9
  rw [map_sum,Finsupp.finset_sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq i,← (hp i).2.2 v]
  dsimp only [L]
  rw [actualPeeledCoordAtMovingTag31,hv,hr]
  have htag : z.2-r+(r+∑ i,t i) = z.2+∑ i,t i := by ring
  rw [htag]
  rfl

omit [CharZero k] in
private theorem singletonAverage31 (P : Palette k I) (R : Grid.Table P) (j : Weight.Key I) :
    Grid.Sym.average R [j] = R [j] := by
  let J := fun _ : Fin 1 => j
  have keys : List.ofFn J = [j] := by simp [J,List.ofFn_succ]
  rw [← keys,Grid.Sym.average_at]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · simp [Grid.Sym.orient_id]
  · intro π _ ne
    apply (ne ?_).elim
    apply Equiv.ext
    intro i
    exact Subsingleton.elim _ _
  · simp

set_option maxHeartbeats 1800000 in
/-- The actual physical even singleton component, no graph, weight,
symmetrization or degree oracle.  The statement exactly matches
genuine_CF_raw_coefficient_on_every_actual_half_grid31. -/
theorem originalSingletonComponentGroundPolynomial31 (o : Weight.Labels I) (P : Palette k I)
    (A : Star.Analytic K k) (j : Weight.Key I) (w : List (E P)) (z : E P) :
    ∃ p : MvPolynomial (Fin w.length) k,
      p.totalDegree ≤ w.length ∧
      ∀ t : Fin w.length → ℤ,
        Unsuspend.component A o P [j] (List.ofFn fun i => ((w.get i).1,t i))
          (z.1,z.2+∑ i,t i) =
          MvPolynomial.eval (fun i => (t i:k)) p := by
  obtain ⟨p,hp,h⟩ := originalRaw9SummedGroundPolynomial31 o P A
    (b:=0) (fun _ : Fin 1 => j) w.get z
  refine ⟨p,by omega,?_⟩
  intro t
  unfold Unsuspend.component
  rw [if_neg (by simp),singletonAverage31 P]
  have raw :
      Unsuspend.row9 o P A.volumes [j] (List.ofFn fun i => ((w.get i).1,t i)) =
        P.basic.repr (Unsuspend.sum9 o P (fun _ : Fin 1 => j)
          (fun i => ((w.get i).1,t i)) (A.volumes 0 w.length)) := by
    have g : ([j] : List (Weight.Key I)).get = fun _ : Fin 1 => j := by
      funext i
      change Fin 1 at i
      have e : i = (0:Fin 1) := Subsingleton.elim _ _
      subst i
      rfl
    let v : Fin w.length → E P := fun i => ((w.get i).1,t i)
    have packed : (⟨(List.ofFn v).length,(List.ofFn v).get⟩ : Σ n, Fin n → E P) =
        ⟨w.length,v⟩ :=
      (List.equivSigmaTuple (α:=E P)).apply_symm_apply (⟨w.length,v⟩ : Σ n, Fin n → E P)
    let G (a : Σ n, Fin n → E P) : E P →₀ k :=
      P.basic.repr (Unsuspend.sum9 o P (fun _ : Fin 1 => j) a.2 (A.volumes 0 a.1))
    have e : G ⟨(List.ofFn v).length,(List.ofFn v).get⟩ = G ⟨w.length,v⟩ :=
      congrArg G packed
    have left : Unsuspend.row9 o P A.volumes [j] (List.ofFn v) =
        G ⟨(List.ofFn v).length,(List.ofFn v).get⟩ := by
      simp only [Unsuspend.row9,g]
      rfl
    have right : G ⟨w.length,v⟩ =
        P.basic.repr (Unsuspend.sum9 o P (fun _ : Fin 1 => j)
          (fun i => ((w.get i).1,t i)) (A.volumes 0 w.length)) := rfl
    exact left.trans (e.trans right)
  rw [raw]
  exact h t

#print axioms degreeOneSubst_bound31
#print axioms degreeOneSubst_eval31
#print axioms originalRaw9SummedGroundPolynomial31
#print axioms originalSingletonComponentGroundPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
end
