import HigherReconstruction.PaperJoins.Sec031CFOriginalInnerBraceSubstitution
-- Append after the actual original_ordinaryBrace_inner_substitution31, or import its installed owner.
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.DiscChart
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe v
variable {K : Type v} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

/-- The true ordered target faces may be compared on the two blocks of this source word. -/
theorem original_post_inner_substitution31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (F : Grid.Table P) {n : ℕ} (X : Fin n → Weight.Key I)
    (hX : ∀ i, 0 ≤ (X i).r)
    (agree : ∀ (π : Equiv.Perm (Fin n)) (c : ℕ) (v : List (E P)),
      (∀ t ∈ v, 0 ≤ t.2) →
      let xs := List.ofFn (X ∘ π)
      Unsuspend.component A o P (xs.take c) v = F (xs.take c) v ∧
      Unsuspend.component A o P (xs.drop c) v = F (xs.drop c) v)
    (w : List (E P)) (hw : ∀ t ∈ w, 0 ≤ t.2) :
    Unsuspend.post (Unsuspend.component A o P) X w = Unsuspend.post F X w := by
  classical
  let U := Unsuspend.component A o P
  have qeq (a b : List (Weight.Key I)) (ha : ∀ x ∈ a, 0 ≤ x.r) (hb : ∀ x ∈ b, 0 ≤ x.r)
      (ea : ∀ v : List (E P), (∀ t ∈ v, 0 ≤ t.2) → U a v = F a v)
      (eb : ∀ v : List (E P), (∀ t ∈ v, 0 ≤ t.2) → U b v = F b v) :
      Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b) (U a) (U b) w =
        Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b) (F a) (F b) w := by
    have ab : Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b) (U a) (U b) w =
        Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b) (F a) (F b) w :=
      original_ordinaryBrace_inner_substitution31 A o P a b hb (F a) (F b) ea eb w hw
    have ba : Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index a) (U b) (U a) w =
        Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index a) (F b) (F a) w :=
      original_ordinaryBrace_inner_substitution31 A o P b a ha (F b) (F a) eb ea w hw
    simp only [Unsuspend.Q₂, Unsuspend.gersten, Pi.smul_apply, Pi.sub_apply, ab, ba]
  let ev : Arrays P →ₗ[k] (E P →₀ k) :=
    { toFun := fun Y => Y w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have scale {c : k} {x y : E P →₀ k} (eqn : x = y) : c • x = c • y :=
    congrArg (fun z : E P →₀ k => c • z) eqn
  change ev (Unsuspend.post U X) = ev (Unsuspend.post F X)
  simp only [Unsuspend.post, map_smul]
  apply scale
  simp only [Grid.Sym.orderedFaces, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro t _
  apply scale
  let xs := List.ofFn (X ∘ t.val.2)
  let c := t.val.1.val
  have hx : ∀ a ∈ xs, 0 ≤ a.r := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hX (t.val.2 i)
  exact qeq (xs.take c) (xs.drop c)
    (fun x hx' => hx x (List.mem_of_mem_take hx'))
    (fun x hx' => hx x (List.mem_of_mem_drop hx'))
    (fun v hv => (agree t.val.2 c v hv).1) (fun v hv => (agree t.val.2 c v hv).2)

#print axioms original_post_inner_substitution31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
