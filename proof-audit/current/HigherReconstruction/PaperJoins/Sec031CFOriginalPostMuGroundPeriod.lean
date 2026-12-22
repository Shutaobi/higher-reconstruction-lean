import HigherReconstruction.PaperJoins.Sec031CFActualComponentBothRates

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular
open PolyComparison PolyComparison.Flow
open HigherReconstruction.Characteristic HigherReconstruction.Characteristic.Unfold
open scoped Classical BigOperators
universe u
variable {K : Type u} {k I : Type} [Field K] [LinearOrder K] [Field k]
  [CharZero k] [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem inputTag31 (j : Weight.Key I) : intChange j - extChange j = 2*j.r := by
  classical
  have h : Weight.weight 1 j.s j.r j.e.degree =
      1 * (Weight.arity j.s j.e.degree - 1 - Weight.deg j.s j.r) +
      Weight.exteriorChange j.s j.e.degree := by apply Weight.convention
  simp [Weight.weight] at h
  change Weight.deg j.s j.r + 1 - Weight.arity j.s j.e.degree -
    Weight.exteriorChange j.s j.e.degree = 2*j.r
  omega

omit [CharZero k] in
private theorem letterTag31 (P : Palette k I) (z : E P) :
    Taylor.internal P false z - Taylor.exterior P z = 2*z.2 := by
  unfold Taylor.internal Taylor.exterior HigherReconstruction.Characteristic.Unfold.wt Palette.g
  dsimp only [step]
  omega

omit [CharZero k] in
private theorem groundTag31 (P : Palette k I) (w : List (E P)) :
    HigherReconstruction.BarTriangular.degree (Taylor.internal P false) w - HigherReconstruction.BarTriangular.degree (Taylor.exterior P) w =
      2*(w.map (fun x => x.2)).sum := by
  induction w with
  | nil => simp [HigherReconstruction.BarTriangular.degree]
  | cons a t ih =>
    have h := letterTag31 P a
    simp only [HigherReconstruction.BarTriangular.degree, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Actual integer Fourier exponent of every nonzero output, before any polynomial restriction. -/
theorem component_period_pos31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n → Weight.Key I) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.component A o P (List.ofFn X) w).support) :
    z.2 = (∑ i, (X i).r) + (w.map (fun x => x.2)).sum := by
  classical
  obtain ⟨hi,he⟩ := component_rates31 A o P hn X w z hz
  have hs : (∑ i, intChange (X i)) - (∑ i, extChange (X i)) = 2*(∑ i, (X i).r) := by
    calc
      _ = ∑ i, (intChange (X i) - extChange (X i)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i, 2*(X i).r := Finset.sum_congr rfl (fun i _ => inputTag31 (X i))
      _ = _ := by rw [Finset.mul_sum]
  have a := groundTag31 P w
  have b := letterTag31 P z
  unfold Taylor.changeInt at hi
  unfold Taylor.changeExt at he
  omega

private theorem sumNatWord31 {T : Type*} (f : T → ℤ) (w : List T)
    (h : ∀ x ∈ w, 0 ≤ f x) : 0 ≤ (w.map f).sum := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem component_nonneg_pos31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n → Weight.Key I) (hx : ∀ i, 0≤(X i).r)
    (w : List (E P)) (hw : ∀ a ∈ w, 0≤a.2) :
    ∀ z ∈ (Unsuspend.component A o P (List.ofFn X) w).support, 0≤z.2 := by
  intro z hz
  rw [component_period_pos31 A o P hn X w z hz]
  exact add_nonneg (Finset.sum_nonneg fun i _ => hx i) (sumNatWord31 _ _ hw)

#print axioms component_period_pos31
#print axioms component_nonneg_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end

-- Append to the positive period consumer; this suffix does not reproduce its proof.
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

/-- The empty aerial operand is the genuine unsuspended binary multiplication. -/
theorem original_mu_period31 (P : Palette k I) (w : List (E P)) (z : E P)
    (hz : z ∈ (Unsuspend.μ P w).support) : z.2 = (w.map (fun a => a.2)).sum := by
  classical
  match w with
  | [] | [_] | _::_::_::_ => simp [Unsuspend.μ] at hz
  | [x,y] =>
    change z ∈ (P.basic.repr (P.basic x * P.basic y)).support at hz
    have h := Hom.coord P ((Hom.basic P x).mul (Hom.basic P y)) z hz
    have hi : Taylor.internal P false z = Taylor.internal P false x + Taylor.internal P false y :=
      congrArg Prod.fst h
    have he : Taylor.exterior P z = Taylor.exterior P x + Taylor.exterior P y := congrArg Prod.snd h
    have hx := letterTag31 P x
    have hy := letterTag31 P y
    have hZ := letterTag31 P z
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega

theorem component_polynomial_word31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (js : List (Weight.Key I)) (hs : ∀ x ∈ js, 0≤x.r)
    (w : List (E P)) (hw : ∀ a ∈ w, 0≤a.2) :
    ∀ z ∈ (Unsuspend.component A o P js w).support, 0≤z.2 := by
  cases js with
  | nil =>
    intro z hz
    rw [Unsuspend.zero_component] at hz
    rw [original_mu_period31 P w z hz]
    exact sumNatWord31 _ _ hw
  | cons j s =>
    have h := component_nonneg_pos31 A o P (n:=(j::s).length) (by simp) (j::s).get
      (fun i => hs _ (List.get_mem _ i)) w hw
    simpa only [List.ofFn_get] using h

omit [CharZero k] in
private theorem ordinaryBrace_zero31 (P : Palette k I) (q : ℤ) (f h : Arrays P)
    (hf : ∀ w : List (E P), (∀ a ∈ w, 0≤a.2) → ∀ z ∈ (f w).support, 0≤z.2)
    (hh : ∀ w : List (E P), (∀ a ∈ w, 0≤a.2) → ∀ z ∈ (h w).support, 0≤z.2)
    (w : List (E P)) (hw : ∀ a ∈ w, 0≤a.2) (z : E P) (hn : ¬0≤z.2) :
    (Unsuspend.ordinaryBrace (Unsuspend.susp P) q f h w) z = 0 := by
  classical
  let ev : (E P →₀ k) →ₗ[k] k :=
    { toFun := fun Y => Y z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (Unsuspend.ordinaryBrace (Unsuspend.susp P) q f h w) = 0
  rw [Unsuspend.ordinaryBrace, map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨⟨l,m,r⟩, hc, rfl⟩ := List.mem_map.mp hy
  change ev ((_ : k) • Finsupp.linearCombination k (fun a => f (l ++ a::r)) (h m)) = 0
  have hw' : ∀ a ∈ l ++ m ++ r, 0≤a.2 := by
    intro a ha
    apply hw
    rw [← Taylor.cuts_eq hc]
    simpa only [List.append_assoc] using ha
  have hm : ∀ a ∈ m, 0≤a.2 := fun a ha => hw' a (by simp [ha])
  have ht : ev (Finsupp.linearCombination k (fun a => f (l ++ a::r)) (h m)) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    have ha' := hh m hm a ha
    have leg : ∀ t ∈ l ++ a::r, 0≤t.2 := by
      intro t hmem
      rcases List.mem_append.mp hmem with hl | hr
      · exact hw' t (by simp [hl])
      · rcases List.mem_cons.mp hr with hta | htr
        · subst t
          exact ha'
        · exact hw' t (by simp [htr])
    have ez : ev (f (l ++ a::r)) = 0 := by
      by_contra nz
      exact hn (hf _ leg z (Finsupp.mem_support_iff.mpr nz))
    rw [map_smul, ez, smul_zero]
  rw [map_smul, ht, smul_zero]

private theorem qtwo_zero31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (a b : List (Weight.Key I))
    (ha : ∀ key : Weight.Key I, key ∈ a → 0 ≤ key.r)
    (hb : ∀ key : Weight.Key I, key ∈ b → 0 ≤ key.r)
    (w : List (E P))
    (hw : ∀ t : E P, t ∈ w → 0 ≤ Prod.snd t)
    (z : E P) (hn : ¬ (0 ≤ Prod.snd z)) :
    (Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b)
      (Unsuspend.component A o P a) (Unsuspend.component A o P b) w) z = 0 := by
  let ev : Arrays P →ₗ[k] k :=
    { toFun := fun X => X w z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f := Unsuspend.component A o P a
  let h := Unsuspend.component A o P b
  have hf := component_polynomial_word31 A o P a ha
  have hh := component_polynomial_word31 A o P b hb
  have ab : ev (Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index b) f h) = 0 :=
    ordinaryBrace_zero31 P _ f h hf hh w hw z hn
  have ba : ev (Unsuspend.ordinaryBrace (Unsuspend.susp P) (Grid.index a) h f) = 0 :=
    ordinaryBrace_zero31 P _ h f hh hf w hw z hn
  change ev (Unsuspend.Q₂ (Unsuspend.susp P) _ _ f h) = 0
  rw [Unsuspend.Q₂, Unsuspend.gersten, map_smul, map_sub, map_smul, ab, ba, smul_zero,
    sub_zero, smul_zero]

/-- The entire target side of the original Seven law preserves the polynomial ground inputs.
The quadratic equation (7) is deliberately not a hypothesis. -/
theorem original_post_polynomial31 (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (X : Fin n → Weight.Key I) (hX : ∀ i, 0≤(X i).r)
    (w : List (E P)) (hw : ∀ a ∈ w, 0≤a.2) :
    ∀ z ∈ (Unsuspend.post (Unsuspend.component A o P) X w).support, 0≤z.2 := by
  classical
  intro z hz
  by_contra hn
  apply Finsupp.mem_support_iff.mp hz
  let ev : Arrays P →ₗ[k] k :=
    { toFun := fun Y => Y w z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev (Unsuspend.post (Unsuspend.component A o P) X) = 0
  have scale {s x : k} (hx : x=0) : s • x=0 := by rw [hx,smul_zero]
  rw [Unsuspend.post, map_smul]
  apply scale
  rw [Grid.Sym.orderedFaces, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [map_smul]
  apply scale
  have hall : ∀ a ∈ (List.ofFn (X ∘ t.val.2)), 0≤a.r := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hX (t.val.2 i)
  exact qtwo_zero31 A o P _ _
    (fun a ha => hall a (List.mem_of_mem_take ha))
    (fun a ha => hall a (List.mem_of_mem_drop ha)) w hw z hn

#print axioms original_mu_period31
#print axioms component_polynomial_word31
#print axioms original_post_polynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativePolynomialPost31
end
