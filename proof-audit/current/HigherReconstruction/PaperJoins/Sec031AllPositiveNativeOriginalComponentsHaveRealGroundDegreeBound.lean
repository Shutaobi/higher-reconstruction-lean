import HigherReconstruction.PaperJoins.Sec031ActualAllGraphGroundBoundAndSingletonComponent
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
open MvPolynomial
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I]

/-- The literal list-valued ordered row9 consumes its ground tuple via
List.get, so transport the entire dependent (m,g) pair together. -/
theorem actual_positive_ordered_row9_polynomial31
    (o : Weight.Labels I) (P : Palette k I) (A : Star.Analytic K k)
    (js : List (Weight.Key I)) (nonempty : js≠[]) (w : List (E P)) (z : E P) :
    ∃ p : MvPolynomial (Fin w.length) k,
      p.totalDegree≤2*(js.length-1)+w.length ∧ ∀ t : Fin w.length→ℤ,
      Unsuspend.row9 o P A.volumes js (List.ofFn fun i=>((w.get i).1,t i))
          (z.1,z.2+∑ i,t i) = MvPolynomial.eval (fun i=>(t i:k)) p := by
  cases js with
  | nil => exact (nonempty rfl).elim
  | cons a l =>
    obtain ⟨p,d,ev⟩ := originalRaw9SummedGroundPolynomial31 o P A
      (b:=l.length) (a::l).get w.get z
    refine ⟨p,?_,?_⟩
    · simp only [List.length_cons,Nat.add_sub_cancel]
      omega
    · intro t
      let y : Fin w.length→E P := fun i=>((w.get i).1,t i)
      let G (v : Σ n : ℕ,Fin n→E P) : E P→₀k :=
        P.basic.repr (Unsuspend.sum9 o P (b:=l.length) (a::l).get v.2 (A.volumes l.length v.1))
      have pair : (⟨(List.ofFn y).length,(List.ofFn y).get⟩ : Σ n:ℕ,Fin n→E P)=⟨w.length,y⟩ :=
        (List.equivSigmaTuple (α:=E P)).apply_symm_apply (⟨w.length,y⟩ : Σ n:ℕ,Fin n→E P)
      have transposed : G ⟨(List.ofFn y).length,(List.ofFn y).get⟩ = G ⟨w.length,y⟩ :=
        congrArg G pair
      have left : Unsuspend.row9 o P A.volumes (a::l) (List.ofFn y) =
          G ⟨(List.ofFn y).length,(List.ofFn y).get⟩ := by
        change P.basic.repr (Unsuspend.sum9 o P (a::l).get (List.ofFn y).get
          (A.volumes l.length (List.ofFn y).length)) = _
        rfl
      have whole := left.trans transposed
      exact (congrArg (fun v : E P→₀ k => v (z.1,z.2+∑ i,t i)) whole).trans (ev t)

/-- Every actual positive CF component, not just a singleton. All ordered
input signs and 1/n! are exactly those of the original invariant average.
The degree bound is 2(n−1)+m, and input powers of either sign are allowed. -/
theorem original_all_positive_invariant_component_ground_polynomial31
    (o : Weight.Labels I) (P : Palette k I) (A : Star.Analytic K k)
    {n : ℕ} (js : Fin n→Weight.Key I) (positive : 0<n) (w : List (E P)) (z : E P) :
    ∃ p : MvPolynomial (Fin w.length) k,
      p.totalDegree≤2*(n-1)+w.length ∧ ∀ t : Fin w.length→ℤ,
      Unsuspend.component A o P (List.ofFn js) (List.ofFn fun i=>((w.get i).1,t i))
        (z.1,z.2+∑ i,t i)=MvPolynomial.eval (fun i=>(t i:k)) p := by
  classical
  let D := 2*(n-1)+w.length
  let s := (n.factorial:k)⁻¹
  let c := fun e : Equiv.Perm (Fin n) => Grid.Sym.orientation k js e
  have nonempty (xs : Fin n→Weight.Key I) : List.ofFn xs≠[] := by
    intro eq
    have h := congrArg List.length eq
    simp only [List.length_ofFn,List.length_nil] at h
    omega
  choose p ph using fun e : Equiv.Perm (Fin n) =>
    actual_positive_ordered_row9_polynomial31 o P A (List.ofFn (js ∘ e)) (nonempty _) w z
  let cp := fun e : Equiv.Perm (Fin n) => C (c e)*p e
  have dc (e : Equiv.Perm (Fin n)) : (cp e).totalDegree≤D := by
    calc
      _ ≤ (C (c e) : MvPolynomial (Fin w.length) k).totalDegree + (p e).totalDegree :=
        totalDegree_mul _ _
      _ ≤ D := by simpa [D] using (ph e).1
  have ds : (∑ e,cp e).totalDegree≤D :=
    totalDegree_finsetSum_le (fun e _ => dc e)
  refine ⟨C s*∑ e,cp e,?_,?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa [D] using ds)
  · intro t
    rw [Unsuspend.component,if_neg (nonempty js),Grid.Sym.average_at]
    simp [s,c,cp,Finset.sum_apply]
    left
    apply Finset.sum_congr rfl
    intro e _
    exact congrArg (fun v:k=>Grid.Sym.orientation k js e*v) ((ph e).2 t)

#print axioms original_all_positive_invariant_component_ground_polynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
end
