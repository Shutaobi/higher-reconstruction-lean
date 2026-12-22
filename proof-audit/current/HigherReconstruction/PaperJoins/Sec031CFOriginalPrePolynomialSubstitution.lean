import HigherReconstruction.HHAngularCFDictionary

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

/-- Same actual Schouten weights, pairing signs and untouched ground word;
the new source letter is proved polynomial before replacing its row. -/
theorem original_pre_polynomial_substitution31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (F : Grid.Table P) {n : ℕ} (X : Fin n → Weight.Key I)
    (hX : ∀ i, 0 ≤ (X i).r) (w : List (E P))
    (agree : ∀ js : List (Weight.Key I), (∀ t ∈ js, 0 ≤ t.r) →
      Unsuspend.component A o P js w = F js w) :
    Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X w =
      Unsuspend.pre F (Grid.CFSource.B o k) X w := by
  classical
  let ev : Arrays P →ₗ[k] (E P →₀ k) :=
    { toFun := fun Y => Y w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have scale {c : k} {x y : E P →₀ k} (h : x = y) : c • x = c • y :=
    congrArg (fun z : E P →₀ k => c • z) h
  have onCons (t : Weight.Key I) (s : Finset (Fin n)) (ht : 0 ≤ t.r) :
      Unsuspend.component A o P (t :: Grid.sublist X s) w =
        F (t :: Grid.sublist X s) w := by
    apply agree
    intro a ha
    rcases List.mem_cons.mp ha with e | e
    · subst a
      exact ht
    · change a ∈ List.map X _ at e
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp e
      exact hX i
  change ev (Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X) =
    ev (Unsuspend.pre F (Grid.CFSource.B o k) X)
  simp only [Unsuspend.pre, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p _
  apply scale
  apply Finset.sum_congr rfl
  intro t ht
  apply scale
  exact onCons t _ (Unsuspend.source_polynomial o _ _ t
    (hX p.val.1) (hX p.val.2) ht)

#print axioms original_pre_polynomial_substitution31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
