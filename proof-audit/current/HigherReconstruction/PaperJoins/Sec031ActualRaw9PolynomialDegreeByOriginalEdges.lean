import HigherReconstruction.PaperJoins.Sec031NativeMultisourceLaurent
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open MvPolynomial
open scoped Classical BigOperators
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] [DecidableEq J]
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000
set_option linter.unusedSectionVars false

/-! This is the bounded refinement of the existing `Laurent.Law`.  Unlike
an arbitrary formal polynomial row, each derivative costs at most one in
total degree; actual incoming flags count those derivatives.  This proof
does NOT assume the boundedness of any graph coefficient. -/
inductive CountedLaw (d : ℕ) : ((J → ℤ) → Exterior k I) → Prop
  | pure (p : MvPolynomial J k) (x : Exterior k I) (h : p.totalDegree ≤ d) :
    CountedLaw d (fun z => atZ z p • x)
  | plus {f g : (J → ℤ) → Exterior k I} (a : CountedLaw d f) (b : CountedLaw d g) :
    CountedLaw d (fun z => f z + g z)

namespace CountedLaw
variable {d e : ℕ} {f g : (J → ℤ) → Exterior k I}

theorem mono (a : CountedLaw d f) (h : d ≤ e) : CountedLaw e f := by
  induction a with
  | pure p x hp => exact .pure p x (hp.trans h)
  | plus a b i j => exact i.plus j

theorem constant (x : Exterior k I) : CountedLaw 0 (fun _ : J → ℤ => x) := by
  simpa only [atZ,map_one,one_smul] using
    (CountedLaw.pure (d:=0) (1 : MvPolynomial J k) x (by simp))

theorem post (a : CountedLaw d f) (L : Module.End k (Exterior k I)) :
    CountedLaw d (fun z => L (f z)) := by
  induction a with
  | pure p x hp => simpa only [map_smul] using CountedLaw.pure p (L x) hp
  | plus a b i j => simpa only [map_add] using i.plus j

theorem scale (a : CountedLaw d f) (p : MvPolynomial J k) (hp : p.totalDegree ≤ e) :
    CountedLaw (d+e) (fun z => atZ z p • f z) := by
  induction a with
  | pure q x hq =>
    have h : (p*q).totalDegree ≤ d+e :=
      (totalDegree_mul _ _).trans (by omega)
    simpa only [atZ,map_mul,smul_smul] using CountedLaw.pure (p*q) x h
  | plus a b i j => simpa only [smul_add] using i.plus j

theorem times (a : CountedLaw d f) (b : CountedLaw e g) :
    CountedLaw (d+e) (fun z => f z * g z) := by
  induction a with
  | pure p x h =>
    simpa only [Nat.add_comm e d,smul_mul_assoc] using
      (b.post (LinearMap.mulLeft k x)).scale p h
  | plus a b' i j => simpa only [add_mul] using i.plus j

theorem coordinate (a : CountedLaw d f) (L : Exterior k I →ₗ[k] k) :
    ∃ p : MvPolynomial J k, p.totalDegree ≤ d ∧ ∀ z, L (f z) = atZ z p := by
  induction a with
  | pure p x h =>
    refine ⟨p*C (L x),(totalDegree_mul _ _).trans (by simpa using h),?_⟩
    intro z
    rw [map_smul,smul_eq_mul,atZ,atZ,map_mul,eval_C]
  | plus a b i j =>
    obtain ⟨p,hp,x⟩ := i
    obtain ⟨q,hq,y⟩ := j
    refine ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),?_⟩
    intro z
    rw [map_add,x,y,atZ,atZ,atZ,map_add]

end CountedLaw

/-- The falling factor for a period hit is a product of exactly r affine
linear factors; no exponent-coordinate bound is a caller premise. -/
theorem falling_total_degree_le (p : MvPolynomial J k)
    (h : p.totalDegree ≤ 1) (r : ℕ) : (falling p r).totalDegree ≤ r := by
  unfold falling
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range r, 1 := by
      apply Finset.sum_le_sum
      intro j _
      refine (totalDegree_sub _ _).trans (max_le h ?_)
      rw [totalDegree_C]
      exact Nat.zero_le _
    _ = r := by simp

theorem vertex_falling_degree (i : J) (j : ℤ) (r : ℕ) :
    (falling (X i + C (j:k)) r).degreeOf i ≤ r := by
  apply (degreeOf_le_totalDegree _ _).trans
  apply falling_total_degree_le
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
  · rw [totalDegree_C]
    exact Nat.zero_le _

theorem exponent_degree_le_one (s : Finset J) : (exponent k s).totalDegree ≤ 1 := by
  unfold exponent
  exact totalDegree_finsetSum_le (fun i _ => by simp)

def CountedRow (s : Finset J) (d : ℕ) (f : (J → ℤ) → Exterior k I) : Prop :=
  ∃ g : (J → ℤ) → Exterior k I, CountedLaw d g ∧
    ∀ z, f z = period k (degreeSum s z) • g z

namespace CountedRow
variable {s t : Finset J} {d e : ℕ} {f g : (J → ℤ) → Exterior k I}

theorem mono (a : CountedRow s d f) (h : d ≤ e) : CountedRow s e f := by
  obtain ⟨u,b,r⟩ := a
  exact ⟨u,b.mono h,r⟩

theorem const (x : Exterior k I) : CountedRow (∅:Finset J) 0 (fun _ => x) := by
  refine ⟨_,CountedLaw.constant x,?_⟩
  intro z
  rw [degreeSum,Finset.sum_empty,show period k 0 = 1 from rfl,one_smul]

theorem input (j : J) (x : Exterior k I) :
    CountedRow {j} 0 (fun z => period k (z j) • x) :=
  ⟨_,CountedLaw.constant x,by intro z; rw [degreeSum,Finset.sum_singleton]⟩

theorem scale (a : CountedRow s d f) (r : k) : CountedRow s d (fun z => r • f z) := by
  obtain ⟨u,b,h⟩ := a
  refine ⟨fun z => atZ z (C r) • u z,?_,?_⟩
  · simpa only [Nat.add_zero] using b.scale (C r) (e:=0) (by rw [totalDegree_C])
  intro z
  dsimp only
  rw [h,smul_comm,atZ,eval_C]

theorem product (a : CountedRow s d f) (b : CountedRow t e g) (h : Disjoint s t) :
    CountedRow (s ∪ t) (d+e) (fun z => f z * g z) := by
  obtain ⟨u,a,r⟩ := a
  obtain ⟨v,b,q⟩ := b
  refine ⟨_,a.times b,?_⟩
  intro z
  dsimp only
  rw [r,q,smul_mul_assoc,mul_smul_comm,← mul_smul,periods,
    degreeSum,degreeSum,degreeSum,Finset.sum_union h]

theorem exteriorHit (a : CountedRow s d f) (i : I) :
    CountedRow s d (fun z => D k i (f z)) := by
  obtain ⟨u,a,h⟩ := a
  refine ⟨_,a.post (D k i),?_⟩
  intro z
  dsimp only
  rw [h]
  exact map_smul (Graph.diff k i) _ _

theorem eulerHit (a : CountedRow s d f) (P : Palette k I) :
    CountedRow s (d+1) (fun z => euler P (f z)) := by
  obtain ⟨u,a,h⟩ := a
  refine ⟨_,((a.post (euler P)).mono (Nat.le_succ d)).plus
    (a.scale (exponent k s) (exponent_degree_le_one s)),?_⟩
  intro z
  dsimp only
  rw [h,euler_period,smul_add,eval_exponent,smul_comm ((degreeSum s z):k)]

theorem periodHit (a : CountedRow s d f) (P : Palette k I) :
    CountedRow s (d+1) (fun z => du P (f z)) := by
  obtain ⟨u,b,h⟩ := a.eulerHit P
  refine ⟨_,b.post (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.scale k I (-1)),?_⟩
  intro z
  dsimp only
  dsimp only at h
  rw [du_apply,h,smul_comm (period k (-1))]
  rfl

theorem coordinate (a : CountedRow s d f) (L : Exterior k I →ₗ[k] k) :
    ∃ p : MvPolynomial J k, p.totalDegree ≤ d ∧
      (∀ i, p.degreeOf i ≤ d) ∧
      ∀ z, L (period k (-degreeSum s z) • f z) = atZ z p := by
  obtain ⟨u,b,h⟩ := a
  obtain ⟨p,hp,hq⟩ := b.coordinate L
  refine ⟨p,hp,fun i => (degreeOf_le_totalDegree p i).trans hp,?_⟩
  intro z
  rw [h z,← mul_smul,periods,neg_add_cancel,show period k 0 = 1 from rfl,one_smul,hq z]

end CountedRow

namespace Angle
variable (P : Palette k I)

/-- Every genuine Label.hit costs at most one. The partialU branch is
literally exponent 1, not an arbitrary unverified high-order derivative. -/
theorem countedGraphHit {s : Finset J} {d : ℕ} {f : (J → ℤ) → Exterior k I}
    (a : CountedRow s d f) (l : Label I) :
    CountedRow s (d+1) (fun z => (l.hit k).act P (f z)) := by
  cases l with
  | exterior i => exact (a.exteriorHit i).mono (Nat.le_succ d)
  | ordinary => simpa only [Label.hit,Hit.act,pow_one] using a.periodHit P
  | logarithmic => exact a.eulerHit P

theorem countedIncoming {s : Finset J} {d : ℕ} {f : (J → ℤ) → Exterior k I}
    (a : CountedRow s d f) {A : Type} (l : List A) (label : A → Label I) :
    CountedRow s (d+l.length)
      (fun z => incoming P (f z) (l.map (fun i => (label i).hit k))) := by
  induction l generalizing d f with
  | nil => simpa only [List.length_nil,Nat.add_zero,List.map_nil] using a
  | cons i l ih =>
    simpa only [List.length_cons,List.map_cons,Nat.add_assoc,Nat.add_comm 1 l.length]
      using ih (countedGraphHit P a (label i))

theorem countedWedge {A : Type} (arr : J → List A) (label : A → Label I)
    (order : List J) (ho : order.Nodup) (v : Inputs J k I) :
    CountedRow order.toFinset (∑ j ∈ order.toFinset, (arr j).length)
      (fun z => wedge P (fun j => (arr j).map (fun e => (label e).hit k))
        order (fun j => period k (z j) • v j)) := by
  induction order with
  | nil =>
    simpa only [List.toFinset_nil,Finset.sum_empty,wedge,List.map_nil,List.prod_nil]
      using (CountedRow.const (J:=J) (1 : Exterior k I))
  | cons j order ih =>
    obtain ⟨hj,ho⟩ := List.nodup_cons.mp ho
    have a := countedIncoming P (CountedRow.input j (v j)) (arr j) label
    have hm : j ∉ order.toFinset := by simpa using hj
    have b := a.product (ih ho) (by simp [hj])
    simpa only [wedge,List.map_cons,List.prod_cons,Nat.zero_add,List.toFinset_cons,
      Finset.singleton_union,Finset.sum_insert hm] using b

variable {b m : ℕ}

/-- Count every actual edge once using incidence and distinctness.
This is the original directed graph, not a separately assumed budget. -/
theorem incoming_count (G : Decorated P b m) :
    (∑ j, (G.incomingOrder j).length) = 2*(b+1)+m-2 := by
  have h (j : Vertex b m) : (G.incomingOrder j).toFinset =
      Finset.univ.filter (fun e : Slot b m => G.dst e = j) := by
    ext e
    simp [G.incidence]
  calc
    _ = ∑ j, (Finset.univ.filter (fun e : Slot b m => G.dst e = j)).card := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← List.toFinset_card_of_nodup (G.distinct j),h j]
    _ = Fintype.card (Slot b m) := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    _ = _ := dimension b m

theorem decorated_counted_row (G : Decorated P b m) (v : Inputs (Vertex b m) k I) :
    CountedRow Finset.univ (2*(b+1)+m-2)
      (fun z => wedge P G.flags G.order (fun j => period k (z j) • v j)) := by
  have h := countedWedge P G.incomingOrder G.label G.order G.unique v
  rw [G.complete,incoming_count P G] at h
  exact h

end Angle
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
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b m : ℕ}
variable (o : Weight.Labels I) (P : Palette k I) (js : Fin (b+1) → Weight.Key I)
  (w : Fin m → E P) (μ : Measure K k b m) (q : Index (profile js) m)

/-- Actual raw formula (9), not a hypothetical degree-bounded packet.
The same original decorated frame and scalar prefactor are retained.
The stronger bound is total degree; every ground degree follows. -/
theorem originalRaw9PolynomialBound31 (L : Exterior k I →ₗ[k] k) :
    ∃ p : MvPolynomial (Vertex b m) k,
      p.totalDegree ≤ 2*(b+1)+m-2 ∧
      (∀ i : Fin m, p.degreeOf (.inr i) ≤ 2*(b+1)+m-2) ∧
      ∀ z : Vertex b m → ℤ,
        L (period k (-degreeSum Finset.univ z) •
          Unsuspend.term9 o P (retuneKeys js z) (retuneGround P w z) μ q.val.1 q.val.2) =
          atZ z p := by
  let D := decorate P o (frame q.val.1) q.val.2 (profile js)
  have h := decorated_counted_row P D (bare o P js w)
  have hb := h.scale (rawScalar o P js w μ q)
  have hfixed : CountedRow Finset.univ (2*(b+1)+m-2)
      (fun z => fixedRead o P js w μ q
        (fun v => period k (z v) • bare o P js w v)) := hb
  obtain ⟨p,hp,hdegree,hpeel⟩ := hfixed.coordinate L
  refine ⟨p,hp,fun i => hdegree (.inr i),?_⟩
  intro z
  rw [raw9_retuned o P js w μ q z]
  exact hpeel z

#print axioms originalRaw9PolynomialBound31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
end
