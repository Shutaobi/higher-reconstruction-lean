import HigherReconstruction.HHAngularGraphBrace
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable [LinearOrder K] (S : Schedule P) (o : Weight.Labels I) (μ : Volumes K k)

theorem on_ofFn (js : Fin (b+1) → Key I) (v : Fin m → E P) :
    S.onKeys o μ js (List.ofFn v) = P.basic.repr (mixed o js v (μ b m) (S.rows js m)) := by
  generalize h : List.ofFn v = w
  have t : m = w.length := by rw [← h,List.length_ofFn]
  subst m
  have e : v = w.get := List.ofFn_injective (h.trans (List.ofFn_get _).symm)
  subst v
  rfl

theorem row_ofFn (js : Fin (b+1) → Key I) :
    S.row o μ (List.ofFn js) = S.onKeys o μ js := by
  generalize h : List.ofFn js = w
  have t : b+1 = w.length := by rw [← h,List.length_ofFn]
  cases w with
  | nil => simp at t
  | cons i w =>
    rw [List.length_cons] at t
    have e := Nat.succ.inj t
    subst b
    have d : js = (i::w).get := List.ofFn_injective (h.trans (List.ofFn_get _).symm)
    subst js
    rfl

theorem aerial_move (j : Track J (Key I)) (z : Var J) :
    aerialInput o k (readK z j) = period k (eval z j.2) • aerialInput o k j.1 := by
  rw [aerialInput,aerialInput,← mul_smul,periods]
  dsimp only [readK,letters]
  rw [add_comm j.1.r,add_assoc]

theorem on_wave (js : Fin (b+1) → Track J (Key I)) (v : Fin m → Track J (E P)) :
    Wave P ((∑ i, (js i).2)+(∑ i, (v i).2))
      (fun z => S.onKeys o μ (readK z ∘ js) (List.ofFn (readG z ∘ v))) := by
  let a : Vertex b m → Move J := Sum.elim (Prod.snd ∘ js) (Prod.snd ∘ v)
  let gs := (S.rows (Prod.fst ∘ js) m).map Subtype.val
  have l := bind_expr (combine_expr P (gs.map (fun G => G.packet (μ b m)))
    (signs P (b:=b) (Prod.fst ∘ v))) a (sample o (Prod.fst ∘ js) (Prod.fst ∘ v))
  have s : ∑ i,a i = (∑ i, (js i).2)+(∑ i, (v i).2) := by
    rw [Fintype.sum_sum_type]
    rfl
  rw [s] at l
  have h (z : Var J) : sample o (readK z ∘ js) (readG z ∘ v) =
      fun i => period k (eval z (a i)) • sample o (Prod.fst ∘ js) (Prod.fst ∘ v) i := by
    funext i
    cases i with
    | inl i => exact aerial_move o (js i) z
    | inr i => exact basic_move (v i) z
  have e (z : Var J) : (S.rows (readK z ∘ js) m).map Subtype.val = gs :=
    S.stable (readK z ∘ js) (Prod.fst ∘ js) (fun _ => rfl) (fun _ => rfl) m
  simp only [on_ofFn,mixed,e,h]
  exact l

theorem row_regular : Regular P (S.row o μ) := by
  intro J js
  cases js with
  | nil => exact Operator.zero P _
  | cons i l =>
    intro w
    have h := on_wave S o μ (J:=J) (b:=l.length) (i::l).get w.get
    have e := tally_fn (i::l).get
    have t := tally_fn w.get
    rw [List.ofFn_get] at e t
    rw [e,t]
    have js (z : Var J) : S.row o μ ((i::l).map (readK z)) = S.onKeys o μ (b:=l.length)
        (readK z ∘ (i::l).get) := by
      have a := row_ofFn S o μ (b:=l.length) (readK z ∘ (i::l).get)
      rw [← List.map_ofFn,List.ofFn_get] at a
      exact a
    simp only [js]
    simp only [← List.map_ofFn,List.ofFn_get] at h
    exact h

#print axioms on_ofFn
#print axioms row_ofFn
#print axioms on_wave
#print axioms row_regular
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
