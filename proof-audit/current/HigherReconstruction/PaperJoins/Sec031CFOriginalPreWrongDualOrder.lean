import HigherReconstruction.PaperJoins.Sec031CFOriginalPostWrongDualOrder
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

private theorem dim_budget31 {J : Type} [DecidableEq J] (s : Finset (Option J)) (r : ℤ) (e : ℕ) :
    Weight.arity s e = Weight.weight 2 s r e + Weight.deg s r + 1 + 2*r := by
  have h₁ : Weight.weight 1 s r e =
      1 * (Weight.arity s e - 1 - Weight.deg s r) + Weight.exteriorChange s e := by
    apply Weight.convention
  have h₂ : Weight.weight 2 s r e =
      2 * (Weight.arity s e - 1 - Weight.deg s r) + Weight.exteriorChange s e := by
    apply Weight.convention
  simp [Weight.weight] at h₁
  omega

/-- A surviving term of the original full signed source bracket consumes exactly one
dual occurrence. Neither key's Laurent exponent nor its optional Euler letter is restricted. -/
theorem original_source_merged_order31 (o : Weight.Labels I) (i j t : Key I)
    (ht : t ∈ Unsuspend.support (Grid.CFSource.B o k) i j) :
    Geometry.order t = Geometry.order i + Geometry.order j - 1 := by
  classical
  have hp := Unsuspend.source_period (k := k) o i j t ht
  have hl : t ∈ Grid.lane I (W:=2) (by decide) (Grid.deg i + Grid.deg j)
      (Weight.wt 2 i + Weight.wt 2 j) := by
    unfold Unsuspend.support at ht
    exact (Finset.mem_filter.mp ht).1
  have hg : Grid.deg t = Grid.deg i + Grid.deg j ∧
      Weight.wt 2 t = Weight.wt 2 i + Weight.wt 2 j := by
    simpa only [Grid.lane_iff] using hl
  have budget (x : Key I) :
      Geometry.order x = Weight.wt 2 x + Grid.deg x + 1 + 2*x.r := by
    exact dim_budget31 x.s x.r x.e.degree
  rw [budget t, budget i, budget j, hp, hg.1, hg.2]
  omega

#print axioms original_source_merged_order31

/-- Direct source-side support. No target equation, Seven, or numerical moment identity. -/
theorem original_pre_wrong_order31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {n : ℕ} (X : Fin n → Key I) (w : List (E P))
    (bad : (∑ i, Geometry.order (X i)) ≠ (w.length : ℤ) + 2*(n : ℤ) - 3) :
    Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X w = 0 := by
  classical
  let ev : Arrays P →ₗ[k] (E P →₀ k) :=
    { toFun := fun F => F w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have scale {c : k} {x : E P →₀ k} (hx : x=0) : c • x=0 := by rw [hx,smul_zero]
  change ev (Unsuspend.pre (Unsuspend.component A o P) (Grid.CFSource.B o k) X) = 0
  rw [Unsuspend.pre, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_smul]
  apply scale
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [map_smul]
  apply scale
  let s := mark p
  have hi : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  have sz : s.card = 2 := by simp [s,mark,hi]
  have len : (Grid.sublist X sᶜ).length = sᶜ.card := by
    change ((Probe.order sᶜ).map X).length = _
    rw [List.length_map]
    have es : (Probe.order sᶜ).toFinset = sᶜ := by
      ext i
      simp [Probe.order_mem]
    exact (List.toFinset_card_of_nodup (Probe.order_unique sᶜ)).symm.trans
      (congrArg Finset.card es)
  have totalLen : s.card + sᶜ.card = n := by
    simp
  have pairOrd : (∑ i ∈ s, Geometry.order (X i)) =
      Geometry.order (X p.val.1) + Geometry.order (X p.val.2) := by
    simp [s,mark,hi]
  have keepOrd : ((Grid.sublist X sᶜ).map Geometry.order).sum =
      ∑ i ∈ sᶜ, Geometry.order (X i) := by
    change (((Probe.order sᶜ).map X).map Geometry.order).sum = _
    rw [List.map_map]
    exact (Probe.order_sum sᶜ (Geometry.order ∘ X)).symm
  have totalOrd := Finset.sum_add_sum_compl s (fun i => Geometry.order (X i))
  rw [pairOrd] at totalOrd
  have outOrd := original_source_merged_order31 (k:=k) o (X p.val.1) (X p.val.2) t ht
  change Unsuspend.component A o P (t :: Grid.sublist X sᶜ) w = 0
  apply Finsupp.ext
  intro z
  change (Unsuspend.component A o P (t :: Grid.sublist X sᶜ) w) z = 0
  by_contra nz
  have hr := original_component_order31 A o P (t :: Grid.sublist X sᶜ) w z
    (Finsupp.mem_support_iff.mpr nz)
  simp only [List.map_cons, List.sum_cons, List.length_cons, keepOrd, len] at hr
  exact bad (by omega)

open Cross.Matrix Cross.Matrix.Intrinsic Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice

/-- The exact signed intrinsic source read for the same canonical physical moments. -/
theorem original_sourceRead_wrong_order31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {n : ℕ} (X : Fin n → Key I) (w : List (E P))
    (bad : (∑ i, Geometry.order (X i)) ≠ (w.length : ℤ) + 2*(n : ℤ) - 3) :
    sourceRead (measured A o P (fun _ _ => frame)) o n (polarized k X) w = 0 := by
  rw [on_inputs, mean A o P (fun _ _ => frame),
    matrixComponent_eq A o P (L := fun _ _ => frame) (fun _ _ => edges_frame)]
  exact original_pre_wrong_order31 A o P X w bad

#print axioms original_pre_wrong_order31
#print axioms original_sourceRead_wrong_order31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
