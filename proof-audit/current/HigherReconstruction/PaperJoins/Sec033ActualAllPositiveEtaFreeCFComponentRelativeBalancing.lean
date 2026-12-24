import HigherReconstruction.PaperJoins.Sec033OriginalEtaFreeActualGraphsHaveConstantGroundCoefficients
import HigherReconstruction.PaperJoins.Sec033ActualEvenRelativeProjectionOnAllFilteredTails
import HigherReconstruction.HHAngularCFApplication

/-! Exact relative ground balancing of every original positive CF source
arity on eta-free keys. Retain actual row9, all invariant-average signs,
and moving-tag coefficients; no replacement of the original component. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow PolyComparison
open scoped Classical BigOperators
variable {K k I : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1100000
set_option maxRecDepth 2500

theorem originalEtaFreeRow9GroundCoefficient33
    (o : Weight.Labels I) (P : Palette k I) (A : Star.Analytic K k)
    (js : List (Weight.Key I)) (hpos : js ≠ [])
    (h : ∀ j ∈ js, Weight.eta j.s = 0) (w : List (E P)) (a : E P) :
    ∃ c : k, ∀ t : Fin w.length→ℤ,
      Unsuspend.row9 o P A.volumes js (List.ofFn fun i=>((w.get i).1,t i))
        (a.1,a.2+∑ i,t i) = c := by
  cases js with
  | nil => exact (hpos rfl).elim
  | cons j l =>
    obtain ⟨c,ev⟩ := originalEtaFreeRaw9GroundCoefficient33 o P A
      (b:=l.length) (j::l).get (fun i => h _ (List.get_mem _ _)) w.get a
    refine ⟨c,?_⟩
    intro t
    let y : Fin w.length→E P := fun i=>((w.get i).1,t i)
    let G (v : Σ n : ℕ,Fin n→E P) : E P→₀k :=
      P.basic.repr (Unsuspend.sum9 o P (b:=l.length) (j::l).get v.2 (A.volumes l.length v.1))
    have pair : (⟨(List.ofFn y).length,(List.ofFn y).get⟩ : Σ n:ℕ,Fin n→E P)=⟨w.length,y⟩ :=
      (List.equivSigmaTuple (α:=E P)).apply_symm_apply (⟨w.length,y⟩ : Σ n, Fin n→E P)
    have transported : G ⟨(List.ofFn y).length,(List.ofFn y).get⟩ = G ⟨w.length,y⟩ :=
      congrArg G pair
    have left : Unsuspend.row9 o P A.volumes (j::l) (List.ofFn y) =
        G ⟨(List.ofFn y).length,(List.ofFn y).get⟩ := by
      change P.basic.repr (Unsuspend.sum9 o P (j::l).get (List.ofFn y).get
        (A.volumes l.length (List.ofFn y).length)) = _
      rfl
    exact (congrArg (fun v : E P→₀ k => v (a.1,a.2+∑ i,t i)) (left.trans transported)).trans (ev t)

/-- All actual invariant-order graph sums retain the same independence
of every integral ground power when the aerial keys are eta-free. -/
theorem originalEtaFreeComponentGroundCoefficient33
    (o : Weight.Labels I) (P : Palette k I) (A : Star.Analytic K k)
    {n : ℕ} (js : Fin n→Weight.Key I) (hpos : 0<n)
    (h : ∀ i, Weight.eta (js i).s = 0) (w : List (E P)) (a : E P) :
    ∃ c : k, ∀ t : Fin w.length→ℤ,
      Unsuspend.component A o P (List.ofFn js) (List.ofFn fun i=>((w.get i).1,t i))
        (a.1,a.2+∑ i,t i) = c := by
  classical
  have nonempty (xs : Fin n→Weight.Key I) : List.ofFn xs≠[] := by
    intro eq
    have h := congrArg List.length eq
    simp only [List.length_ofFn,List.length_nil] at h
    omega
  have ht (e : Equiv.Perm (Fin n)) (j : Weight.Key I) (hj : j∈List.ofFn (js ∘ e)) :
      Weight.eta j.s=0 := by
    rcases List.mem_ofFn.mp hj with ⟨i,hi⟩
    rw [←hi]
    exact h (e i)
  choose c hc using fun e : Equiv.Perm (Fin n) =>
    originalEtaFreeRow9GroundCoefficient33 o P A (List.ofFn (js ∘ e)) (nonempty _) (ht e) w a
  refine ⟨(n.factorial:k)⁻¹ * ∑ e : Equiv.Perm (Fin n), Grid.Sym.orientation k js e * c e,?_⟩
  intro t
  rw [Unsuspend.component,if_neg (nonempty js),Grid.Sym.average_at]
  let v := List.ofFn (fun i=>((w.get i).1,t i))
  let q : E P := (a.1,a.2+∑ i,t i)
  let E : (List (E P) → E P→₀ k) →ₗ[k] k := (Finsupp.lapply q).comp (LinearMap.proj v)
  change E ((n.factorial:k)⁻¹ • ∑ e : Equiv.Perm (Fin n),
      Grid.Sym.orientation k js e • Unsuspend.row9 o P A.volumes (List.ofFn (js ∘ e))) = _
  rw [map_smul,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply congrArg ((n.factorial:k)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro e _
  exact congrArg (fun x:k=>Grid.Sym.orientation k js e*x) (hc e t)

/-- For every eta-free original source word, the actual original even
unsuspended CF array is genuine period-multilinear. This is an equality
with the already independently defined/checked relative projection. -/
theorem originalEtaFreeComponentBalanced33
    (o : Weight.Labels I) (P : Palette k I) (A : Star.Analytic K k)
    {n : ℕ} (js : Fin n→Weight.Key I) (hpos : 0<n)
    (h : ∀ i, Weight.eta (js i).s = 0) :
    PeriodBalanced33 1 (Unsuspend.component A o P (List.ofFn js)) := by
  have eq : evenRelativeProjection33 (Unsuspend.component A o P (List.ofFn js)) =
      Unsuspend.component A o P (List.ofFn js) := by
    funext w
    ext a
    let m := periodPower33 w
    let b : E P := (a.1,a.2-m)
    let t : Fin w.length→ℤ := fun i => (w.get i).2
    let z : Fin w.length→ℤ := fun _ => 0
    obtain ⟨c,hc⟩ := originalEtaFreeComponentGroundCoefficient33 o P A js hpos h w b
    have read1 := hc t
    have read0 := hc z
    have wt : List.ofFn (fun i => ((w.get i).1,t i)) = w := by
      simpa only [t,Prod.mk.eta] using List.ofFn_get w
    have w0 : List.ofFn (fun i => ((w.get i).1,z i)) = periodGround33 w := by
      unfold periodGround33 plain
      simp only [List.map_map,Function.comp_def]
      have h := congrArg (List.map (fun x : E P=>(x.1,(0:ℤ)))) (List.ofFn_get w)
      rw [List.map_ofFn] at h
      exact h
    have tsum : (∑ i,t i) = m := by
      unfold m periodPower33
      rw [← List.sum_ofFn]
      have e : List.ofFn t = w.map Prod.snd := by
        have h := congrArg (List.map (Prod.snd : E P→ℤ)) (List.ofFn_get w)
        rw [List.map_ofFn] at h
        exact h
      rw [e]
    have zsum : (∑ i,z i)=0 := by simp [z]
    rw [wt,tsum] at read1
    rw [w0,zsum,add_zero] at read0
    have ba : (b.1,b.2+m) = a := by
      exact Prod.ext rfl (by dsimp [b]; omega)
    rw [evenRelativeProjection_eval33,←ba,shift_coeff33]
    exact read0.trans read1.symm
  rw [← eq]
  exact evenRelativeProjection_balanced33 _

#print axioms originalEtaFreeRow9GroundCoefficient33
#print axioms originalEtaFreeComponentGroundCoefficient33
#print axioms originalEtaFreeComponentBalanced33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeLaurentRead31
