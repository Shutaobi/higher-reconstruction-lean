import HigherReconstruction.PaperJoins.Sec031ActualRaw9PolynomialDegreeByOriginalEdges
import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive

/-! A true (1,1) graph-pair CUT, not merely an affine substitution assertion.
The inner selected coordinate is the actual exterior tag at the very
outer insertion site.  The period sent to that site is the sum of the
inner ground periods PLUS the actual singleton source period.  No
L-infinity law, bracket comparison, or extra graph-degree hypothesis is
used.  This handles each original graph pair before the final sums and
the whole mixed odd signed identity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open MvPolynomial
open scoped Classical BigOperators

section Affine
variable {k J : Type} [Field k] [Fintype J]

private def axisAtom (a b : k) : MvPolynomial Unit k :=
  C a * X () + C b

private theorem axisAtom_degree (a b : k) : (axisAtom a b).totalDegree ≤ 1 := by
  unfold axisAtom
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

/-- Explicit polynomial on the one-dimensional affine test line;
it is assembled from the actual finite monomial support. -/
def restrictAffineLine31 (p : MvPolynomial J k) (a b : J → k) :
    MvPolynomial Unit k :=
  ∑ e ∈ p.support, C (p.coeff e) * ∏ i, (axisAtom (a i) (b i))^(e i)

theorem restrictAffineLine_degree31 (p : MvPolynomial J k) (a b : J → k) :
    (restrictAffineLine31 p a b).totalDegree ≤ p.totalDegree := by
  unfold restrictAffineLine31
  apply totalDegree_finsetSum_le
  intro e he
  calc
    _ ≤ (C (p.coeff e) : MvPolynomial Unit k).totalDegree +
        (∏ i, (axisAtom (a i) (b i))^(e i)).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i, e i := by
      rw [totalDegree_C,zero_add]
      refine (totalDegree_finset_prod _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      refine (totalDegree_pow _ _).trans ?_
      have h := Nat.mul_le_mul_left (e i) (axisAtom_degree (a i) (b i))
      simpa only [Nat.mul_one] using h
    _ = e.sum (fun _ n => n) := by
      rw [Finsupp.sum_fintype]
      intros
      rfl
    _ ≤ p.totalDegree := le_totalDegree he

theorem restrictAffineLine_eval31 (p : MvPolynomial J k) (a b : J → k) (t : k) :
    eval (fun _ : Unit => t) (restrictAffineLine31 p a b) =
      eval (fun i => a i*t+b i) p := by
  unfold restrictAffineLine31
  conv_rhs => rw [MvPolynomial.eval_eq']
  simp only [map_sum,map_mul,map_prod,map_pow,axisAtom,map_add,eval_C,eval_X]

end Affine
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
open NativeOddPhysicalRows31
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {mi mo : ℕ}

private def lineInnerSlope (a : Fin mi → ℤ) : Vertex 0 mi → ℤ :=
  Sum.elim (fun _ => 0) a
private def lineInnerOffset (j : Weight.Key I) (b : Fin mi → ℤ) : Vertex 0 mi → ℤ :=
  Sum.elim (fun _ => j.r) b
private def lineOuterSlope (cut : Fin mo) (a : Fin mi → ℤ) (c : Fin mo → ℤ) :
    Vertex 0 mo → ℤ :=
  Sum.elim (fun _ => 0) (fun v => if v = cut then ∑ i,a i else c v)
private def lineOuterOffset (j h : Weight.Key I) (cut : Fin mo)
    (b : Fin mi → ℤ) (d : Fin mo → ℤ) : Vertex 0 mo → ℤ :=
  Sum.elim (fun _ => h.r) (fun v => if v = cut then j.r + ∑ i,b i else d v)

private def atLine {J : Type} (a b : J → ℤ) (t : ℤ) : J → ℤ :=
  fun v => a v*t+b v

/-- Exact original inner projected read.  The chosen label is the same
as the exterior label of the original outer insertion site. -/
def actualCutLineRead31 (o : Weight.Labels I) (P : Palette k I)
    (A : Star.Analytic K k) (j h : Weight.Key I)
    (wi : Fin mi → E P) (wo : Fin mo → E P) (cut : Fin mo)
    (qi : Index (profile (fun _ : Fin 1 => j)) mi)
    (qo : Index (profile (fun _ : Fin 1 => h)) mo)
    (a b : Fin mi → ℤ) (c d : Fin mo → ℤ)
    (L : Exterior k I →ₗ[k] k) (t : ℤ) : k :=
  let zi := atLine (lineInnerSlope a) (lineInnerOffset j b) t
  let zo := atLine (lineOuterSlope cut a c) (lineOuterOffset j h cut b d) t
  P.basic.coord ((wo cut).1,0) (period k (-degreeSum Finset.univ zi) •
    Unsuspend.term9 o P (retuneKeys (fun _ : Fin 1 => j) zi)
      (retuneGround P wi zi) (A.volumes 0 mi) qi.val.1 qi.val.2) *
  L (period k (-degreeSum Finset.univ zo) •
    Unsuspend.term9 o P (retuneKeys (fun _ : Fin 1 => h) zo)
      (retuneGround P wo zo) (A.volumes 0 mo) qo.val.1 qo.val.2)

/-- The incoming value at the cut is not independently retuned.
For any actual nonzero output of the inner physical singleton on
the doubled affine ground word, its half tag is exactly the chosen
outer inserted period.  This is the already proved Fourier law,
not an assumed `z` support or bracket compatibility condition. -/
theorem actualCutLineSameTag31 (o : Weight.Labels I) (P : Palette k I)
    (A : Star.Analytic K k) (j h : Weight.Key I)
    (wi : Fin mi → E P) (cut : Fin mo)
    (a b : Fin mi → ℤ) (c d : Fin mo → ℤ) (t : ℤ) (z : E P)
    (hz : z ∈ (physicalOddCF31 A o P [j]
      (List.ofFn fun i : Fin mi => ((wi i).1,2*(a i*t+b i)))).support) :
    (atLine (lineOuterSlope cut a c) (lineOuterOffset j h cut b d) t) (.inr cut) =
      z.2/2 := by
  let w := List.ofFn fun i : Fin mi => ((wi i).1,2*(a i*t+b i))
  let X := fun _ : Fin 1 => j
  have keys : List.ofFn X = [j] := by simp [X,List.ofFn_succ]
  have fq := original_odd_all_physical_exact_Fourier_tag31 A o P
    (n:=1) (by decide) X w z (by simpa only [keys,w] using hz)
  change z.2 = (w.map Prod.snd).sum + 2*(∑ i,(X i).r) at fq
  have fsum : (w.map Prod.snd).sum = 2*((∑ i,a i)*t+∑ i,b i) := by
    simp only [w,List.map_ofFn,Function.comp_def,List.sum_ofFn]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  simp only [X,Fin.sum_univ_one,fsum] at fq
  have hs : lineOuterSlope cut a c (.inr cut) = ∑ i,a i := by simp [lineOuterSlope]
  have hb : lineOuterOffset j h cut b d (.inr cut) = j.r+∑ i,b i := by simp [lineOuterOffset]
  unfold atLine
  rw [hs,hb]
  omega

/-- Each true (1,1) selected original graph pair along the same cut
has a normalized coefficient polynomial of degree at most mi+mo.
For ground word arity mi+mo-1 this is the desired arity-two width.
The outer input is the original inner tag, not an unconstrained
aerial or ground variable; the affine map is implemented above. -/
theorem actualSingletonGraphPairCutPolynomial31 (o : Weight.Labels I) (P : Palette k I)
    (A : Star.Analytic K k) (j h : Weight.Key I)
    (wi : Fin mi → E P) (wo : Fin mo → E P) (cut : Fin mo)
    (qi : Index (profile (fun _ : Fin 1 => j)) mi)
    (qo : Index (profile (fun _ : Fin 1 => h)) mo)
    (a b : Fin mi → ℤ) (c d : Fin mo → ℤ)
    (L : Exterior k I →ₗ[k] k) :
    ∃ p : MvPolynomial Unit k,
      p.totalDegree ≤ mi+mo ∧
      ∀ t : ℤ, MvPolynomial.eval (fun _ : Unit => (t:k)) p =
        actualCutLineRead31 o P A j h wi wo cut qi qo a b c d L t := by
  obtain ⟨pi,hi,_,ei⟩ := originalRaw9PolynomialBound31 o P
    (fun _ : Fin 1 => j) wi (A.volumes 0 mi) qi
    (P.basic.coord ((wo cut).1,0))
  obtain ⟨po,ho,_,eo⟩ := originalRaw9PolynomialBound31 o P
    (fun _ : Fin 1 => h) wo (A.volumes 0 mo) qo L
  have hi' : pi.totalDegree ≤ mi := by omega
  have ho' : po.totalDegree ≤ mo := by omega
  let p := restrictAffineLine31 pi
    (fun v => (lineInnerSlope a v:k)) (fun v => (lineInnerOffset j b v:k))
  let q := restrictAffineLine31 po
    (fun v => (lineOuterSlope cut a c v:k)) (fun v => (lineOuterOffset j h cut b d v:k))
  have hp : p.totalDegree ≤ mi := (restrictAffineLine_degree31 _ _ _).trans hi'
  have hq : q.totalDegree ≤ mo := (restrictAffineLine_degree31 _ _ _).trans ho'
  refine ⟨p*q,(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp hq),?_⟩
  intro t
  have ep : MvPolynomial.eval (fun _ : Unit => (t:k)) p =
    atZ (atLine (lineInnerSlope a) (lineInnerOffset j b) t) pi := by
    dsimp only [p]
    rw [restrictAffineLine_eval31]
    simp only [atZ,atLine,Int.cast_add,Int.cast_mul]
  have eq : MvPolynomial.eval (fun _ : Unit => (t:k)) q =
    atZ (atLine (lineOuterSlope cut a c) (lineOuterOffset j h cut b d) t) po := by
    dsimp only [q]
    rw [restrictAffineLine_eval31]
    simp only [atZ,atLine,Int.cast_add,Int.cast_mul]
  rw [map_mul,ep,eq,← ei,← eo]
  rfl

#print axioms restrictAffineLine_degree31
#print axioms restrictAffineLine_eval31
#print axioms actualCutLineSameTag31
#print axioms actualSingletonGraphPairCutPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
end
