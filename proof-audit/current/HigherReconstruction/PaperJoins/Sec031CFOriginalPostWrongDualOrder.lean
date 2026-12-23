import HigherReconstruction.HHAngularCFDictionary
import HigherReconstruction.HHAngularCFIntrinsic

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

private theorem dim_word_sum31 {T : Type} (u : List T) (f : T → ℤ) :
    (∑ i : Fin u.length, f (u.get i)) = (u.map f).sum := by
  calc
    _ = (List.ofFn (fun i : Fin u.length => f (u.get i))).sum := by rw [List.sum_ofFn]
    _ = _ := by rw [List.ofFn_comp' u.get f, List.ofFn_get]

private theorem dim_raw31 (o : Weight.Labels I) (P : Palette k I) (v : Volumes K k)
    (js : List (Key I)) (hne : js ≠ []) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.row9 o P v js w).support) :
    (js.map Geometry.order).sum = (w.length : ℤ) + 2 * (js.length : ℤ) - 2 := by
  classical
  cases js with
  | nil => exact (hne rfl).elim
  | cons a l =>
    let X : Fin (l.length + 1) → Key I := (a::l).get
    let M := v l.length w.length
    change z ∈ (P.basic.repr (Unsuspend.sum9 o P X w.get M)).support at hz
    have hm : z ∈ (P.basic.repr
        (mixed o X w.get M ((schedule P o).rows X w.length))).support := by
      apply Finsupp.mem_support_iff.mpr
      rw [expansion, Unsuspend.sum_passage, map_smul, Finsupp.smul_apply]
      refine mul_ne_zero ?_ (Finsupp.mem_support_iff.mp hz)
      unfold Weight.χ
      split <;> norm_num
    have hr := (mixed_support o X w.get M ((schedule P o).rows X w.length) hm).1
    rw [← dim_word_sum31 (a::l) Geometry.order]
    change (∑ i : Fin (l.length + 1), Geometry.order (X i)) =
      (w.length : ℤ) + 2 * ((l.length + 1 : ℕ) : ℤ) - 2
    omega

private theorem dim_positive31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0 < n) (X : Fin n → Key I) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.component A o P (List.ofFn X) w).support) :
    (∑ i, Geometry.order (X i)) = (w.length : ℤ) + 2 * (n : ℤ) - 2 := by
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
  have hraw := dim_raw31 o P A.volumes (List.ofFn (X ∘ π))
    (by simp [Nat.ne_of_gt hn]) w z (Finsupp.mem_support_iff.mpr hπ)
  have rid : ((List.ofFn (X ∘ π)).map Geometry.order).sum = ∑ i, Geometry.order (X i) := by
    rw [List.map_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp π (fun i => Geometry.order (X i))
  rw [← rid]
  simpa only [List.length_ofFn] using hraw

/-- Includes the empty source: the only ground length allowed there is two. -/
theorem original_component_order31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (js : List (Key I)) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.component A o P js w).support) :
    (js.map Geometry.order).sum = (w.length : ℤ) + 2 * (js.length : ℤ) - 2 := by
  cases js with
  | nil =>
    rw [Unsuspend.zero_component] at hz
    match w with
    | [] | [_] | _::_::_::_ => simp [Unsuspend.μ] at hz
    | [_,_] => norm_num
  | cons j js =>
    have hp := dim_positive31 A o P (n := (j::js).length) (by simp) (j::js).get w z
      (by simpa only [List.ofFn_get] using hz)
    rw [← dim_word_sum31 (j::js) Geometry.order]
    exact hp

private theorem dim_component_zero31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (js : List (Key I)) (w : List (E P))
    (bad : (js.map Geometry.order).sum ≠ (w.length : ℤ) + 2 * (js.length : ℤ) - 2) :
    Unsuspend.component A o P js w = 0 := by
  apply Finsupp.ext
  intro z
  change (Unsuspend.component A o P js w) z = 0
  by_contra nz
  exact bad (original_component_order31 A o P js w z (Finsupp.mem_support_iff.mpr nz))

private theorem dim_brace_zero31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (a b : List (Key I)) (w : List (E P))
    (bad : (a.map Geometry.order).sum + (b.map Geometry.order).sum ≠
      (w.length : ℤ) + 2 * ((a.length : ℤ) + (b.length : ℤ)) - 3) :
    Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b)
      (Unsuspend.component A o P a) (Unsuspend.component A o P b) w = 0 := by
  classical
  rw [Unsuspend.ordinaryBrace]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨⟨l,h,r⟩, hc, rfl⟩ := List.mem_map.mp hy
  suffices hz : Finsupp.linearCombination k
      (fun t => Unsuspend.component A o P a (l ++ t::r))
      (Unsuspend.component A o P b h) = 0 by
    rw [hz, smul_zero]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro t ht
  have hb := original_component_order31 A o P b h t ht
  have lw := congrArg (fun v : List (E P) => v.length) (Taylor.cuts_eq hc)
  simp only [List.length_append] at lw
  have ha : (a.map Geometry.order).sum ≠
      ((l ++ t::r).length : ℤ) + 2 * (a.length : ℤ) - 2 := by
    intro houter
    simp only [List.length_append, List.length_cons] at houter
    exact bad (by omega)
  rw [dim_component_zero31 A o P a (l ++ t::r) ha, smul_zero]

private theorem dim_Q₂_zero31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (a b : List (Key I)) (w : List (E P))
    (bad : (a.map Geometry.order).sum + (b.map Geometry.order).sum ≠
      (w.length : ℤ) + 2 * ((a.length : ℤ) + (b.length : ℤ)) - 3) :
    Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b)
      (Unsuspend.component A o P a) (Unsuspend.component A o P b) w = 0 := by
  let ev : Arrays P →ₗ[k] (E P →₀ k) :=
    { toFun := fun F => F w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f := Unsuspend.component A o P a
  let h := Unsuspend.component A o P b
  have ab : ev (Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b) f h) = 0 :=
    dim_brace_zero31 A o P a b w bad
  have ba : ev (Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index a) h f) = 0 :=
    dim_brace_zero31 A o P b a w (by intro eq; exact bad (by omega))
  change ev (Unsuspend.Q₂ (Unsuspend.susp P) _ _ f h) = 0
  rw [Unsuspend.Q₂, Unsuspend.gersten, map_smul, map_sub, map_smul, ab, ba, smul_zero,
    sub_zero, smul_zero]

/-- The *whole* target value of (7) vanishes off the boundary-edge arity.
No polynomial-degree assumption, specified sign/weight, or formality equation is needed. -/
theorem original_post_wrong_order31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {n : ℕ} (X : Fin n → Key I) (w : List (E P))
    (bad : (∑ i, Geometry.order (X i)) ≠ (w.length : ℤ) + 2 * (n : ℤ) - 3) :
    Unsuspend.post (Unsuspend.component A o P) X w = 0 := by
  classical
  let ev : Arrays P →ₗ[k] (E P →₀ k) :=
    { toFun := fun F => F w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (Unsuspend.post (Unsuspend.component A o P) X) = 0
  have scale {c : k} {x : E P →₀ k} (hx : x=0) : c • x=0 := by rw [hx,smul_zero]
  rw [Unsuspend.post, map_smul]
  apply scale
  rw [Grid.Sym.orderedFaces, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [map_smul]
  apply scale
  let xs := List.ofFn (X ∘ t.val.2)
  let a := xs.take t.val.1.val
  let b := xs.drop t.val.1.val
  have both : a ++ b = xs := List.take_append_drop _ _
  have hsum : (a.map Geometry.order).sum + (b.map Geometry.order).sum =
      ∑ i, Geometry.order (X i) := by
    calc
      _ = ((a ++ b).map Geometry.order).sum := by rw [List.map_append, List.sum_append]
      _ = (xs.map Geometry.order).sum := by rw [both]
      _ = _ := by
        dsimp only [xs]
        rw [List.map_ofFn, List.sum_ofFn]
        exact Equiv.sum_comp t.val.2 (fun i => Geometry.order (X i))
  have hlen : a.length + b.length = n := by
    calc
      _ = (a ++ b).length := by simp only [List.length_append]
      _ = xs.length := congrArg List.length both
      _ = n := by simp [xs]
  apply dim_Q₂_zero31 A o P a b w
  intro eq
  exact bad (by omega)

open Cross.Matrix Cross.Matrix.Intrinsic Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice

/-- The same canonical frame moments before post is expanded; this is the targetRead
which occurs in the finite physical input. -/
theorem original_targetRead_wrong_order31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {n : ℕ} (X : Fin n → Key I) (w : List (E P))
    (bad : (∑ i, Geometry.order (X i)) ≠ (w.length : ℤ) + 2 * (n : ℤ) - 3) :
    targetRead (measured A o P (fun _ _ => frame)) n (polarized k X) w = 0 := by
  rw [on_outputs, mean A o P (fun _ _ => frame),
    matrixComponent_eq A o P (L := fun _ _ => frame) (fun _ _ => edges_frame)]
  exact original_post_wrong_order31 A o P X w bad

#print axioms original_component_order31
#print axioms original_post_wrong_order31
#print axioms original_targetRead_wrong_order31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
