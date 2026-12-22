import HigherReconstruction.PaperJoins.Sec031CFOriginalPostMuGroundPeriod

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

/-- Replace both operations in one actual ordered target brace using equality
only on polynomial ground words. The middle value is used before summing or cancellation. -/
theorem original_ordinaryBrace_inner_substitution31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (a b : List (Weight.Key I))
    (hb : ∀ key : Weight.Key I, key ∈ b → 0 ≤ key.r) (F H : Arrays P)
    (hF : ∀ w : List (E P), (∀ t ∈ w, 0≤t.2) → Unsuspend.component A o P a w = F w)
    (hH : ∀ w : List (E P), (∀ t ∈ w, 0≤t.2) → Unsuspend.component A o P b w = H w)
    (w : List (E P)) (hw : ∀ t ∈ w, 0≤t.2) :
    Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b)
        (Unsuspend.component A o P a) (Unsuspend.component A o P b) w =
      Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b) F H w := by
  classical
  unfold Unsuspend.ordinaryBrace
  refine congrArg (fun ys : List (E P →₀ k) => ys.sum) ?_
  apply List.map_congr_left
  rintro ⟨l,v,r⟩ hcut
  have hwhole : ∀ t ∈ l ++ v ++ r, 0≤t.2 := by
    intro t ht
    apply hw
    rw [← Taylor.cuts_eq hcut]
    simpa only [List.append_assoc] using ht
  have hv : ∀ t ∈ v, 0≤t.2 := fun t ht => hwhole t (by simp [ht])
  have eqv : Finsupp.linearCombination k (fun t => Unsuspend.component A o P a (l ++ t::r))
        (Unsuspend.component A o P b v) =
      Finsupp.linearCombination k (fun t => F (l ++ t::r)) (H v) := by
    rw [← hH v hv]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := component_polynomial_word31 A o P b hb v hv t ht
    rw [hF _ (fun x hx => by
      rcases List.mem_append.mp hx with hl | hr
      · exact hwhole x (by simp [hl])
      · rcases List.mem_cons.mp hr with hxt | hxr
        · subst x
          exact ht'
        · exact hwhole x (by simp [hxr]))]
  rw [eqv]

#print axioms original_ordinaryBrace_inner_substitution31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
