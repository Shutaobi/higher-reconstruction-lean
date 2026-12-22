import HigherReconstruction.HHAngularCFDictionary

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular
open PolyComparison PolyComparison.Flow
open Weight (Key)
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
universe u
variable {K : Type u} {k I : Type} [Field K] [LinearOrder K]
  [Field k] [CharZero k] [Fintype I] [DecidableEq I]

private theorem sum_from_list31 {T : Type} (xs : List T) (f : T → ℤ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  calc
    _ = (List.ofFn (fun i : Fin xs.length => f (xs.get i))).sum := by rw [List.sum_ofFn]
    _ = _ := by rw [List.ofFn_comp' xs.get f, List.ofFn_get]

private theorem raw_rates31 (o : Weight.Labels I) (P : Palette k I) (v : Volumes K k)
    (js : List (Key I)) (hne : js ≠ []) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.row9 o P v js w).support) :
    Taylor.changeInt P false w z = (js.map intChange).sum ∧
      Taylor.changeExt P w z = (js.map extChange).sum := by
  classical
  cases js with
  | nil => exact (hne rfl).elim
  | cons a l =>
    let X : Fin (l.length+1) → Key I := (a::l).get
    let M := v l.length w.length
    change z ∈ (P.basic.repr (Unsuspend.sum9 o P X w.get M)).support at hz
    have hm : z ∈ (P.basic.repr
        (mixed o X w.get M ((schedule P o).rows X w.length))).support := by
      apply Finsupp.mem_support_iff.mpr
      rw [expansion, Unsuspend.sum_passage, map_smul, Finsupp.smul_apply]
      refine mul_ne_zero ?_ (Finsupp.mem_support_iff.mp hz)
      unfold Weight.χ
      split <;> norm_num
    have hr := (mixed_support o X w.get M ((schedule P o).rows X w.length) hm).2
    have hi : Taylor.changeInt P false w z =
        ∑ i : Fin (a::l).length, intChange ((a::l).get i) := by
      simpa only [X, List.ofFn_get] using hr.1
    have he : Taylor.changeExt P w z =
        ∑ i : Fin (a::l).length, extChange ((a::l).get i) := by
      simpa only [X, List.ofFn_get] using hr.2
    exact ⟨hi.trans (sum_from_list31 (a::l) intChange),
      he.trans (sum_from_list31 (a::l) extChange)⟩

/-- The positive component occurring on BOTH sides of the original Seven post.
No assumption on the measure, Seven, or separately measured weights. -/
theorem component_rates31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0 < n) (X : Fin n → Key I) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.component A o P (List.ofFn X) w).support) :
    Taylor.changeInt P false w z = (∑ i, intChange (X i)) ∧
      Taylor.changeExt P w z = (∑ i, extChange (X i)) := by
  classical
  let ev : Arrays P →ₗ[k] k :=
    { toFun := fun Y => Y w z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hv : ev (Unsuspend.component A o P (List.ofFn X)) ≠ 0 :=
    Finsupp.mem_support_iff.mp hz
  have hex : ∃ π : Equiv.Perm (Fin n),
      ev (Unsuspend.row9 o P A.volumes (List.ofFn (X ∘ π))) ≠ 0 := by
    by_contra! allzero
    apply hv
    rw [Unsuspend.component, if_neg (by simp [Nat.ne_of_gt hn]), Grid.Sym.average_at]
    simp only [map_smul, map_sum, allzero, smul_zero, Finset.sum_const_zero]
  obtain ⟨π,hπ⟩ := hex
  have hraw := raw_rates31 o P A.volumes (List.ofFn (X ∘ π))
    (by simp [Nat.ne_of_gt hn]) w z (Finsupp.mem_support_iff.mpr hπ)
  have reindex (f : Key I → ℤ) : ((List.ofFn (X ∘ π)).map f).sum = ∑ i, f (X i) := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp π (fun i => f (X i))
  exact ⟨hraw.1.trans (reindex intChange), hraw.2.trans (reindex extChange)⟩

#print axioms component_rates31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
