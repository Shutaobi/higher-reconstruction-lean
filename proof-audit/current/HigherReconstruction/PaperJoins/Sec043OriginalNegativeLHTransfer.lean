import HigherReconstruction.PaperJoins.Sec043OriginalFixedRelative
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHBinaryProjection
import HigherReconstruction.PaperJoins.Sec051NativeLHTotalUnaryRepresentatives

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
  HigherReconstruction.HHBarMap.DGSide HigherReconstruction.HHArityCone
open HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

universe u
variable {k : Type u} [Field k] (X : Negative k) (h₀ : Nontrivial (H X.D 0))

abbrev originalLive43 : Anchor.Live k := ⟨X.D, h₀⟩

theorem originalNontrivial43 (hh : Nontrivial (H X.D 0)) : Nontrivial X.D.T :=
  ⟨⟨1, 0, Anchor.Local.one_ne (originalLive43 X hh)⟩⟩

variable (B : HomBasis X.D)

def originalLHChart43 : Anchor.Local.Coordinates (originalLive43 X h₀) where
  I := B.I
  b := B.b
  deg i := B.g i + 1
  u := B.u₀
  un := B.unit
  degree_unit := (congrArg (fun n : ℤ => n + 1) B.unitGrade).trans (by decide)
  wt := B.grade
  coeff := fun _ _ hx i hi => B.support hx i hi

theorem originalLHWeight43 (i : B.I) : (originalLHChart43 X h₀ B).w i = B.g i := by
  change B.g i + 1 - 1 = B.g i
  omega

def originalLHFibre43 (lh : Anchor.Local.LHInput k) :
    Anchor.Local.Fibre (originalLHChart43 X h₀ B) := by
  let P := originalLHChart43 X h₀ B
  exact Classical.choice (lh (originalLive43 X h₀) P (Anchor.Local.unitClass _)
    P.raw_degree P.raw_zero P.uncurved P.raw_square P.raw_unit P.raw_split)

theorem originalLHOperations43 (w : List B.I) : (originalLHChart43 X h₀ B).raw w = B.raw.m w := by
  match w with
  | [] => rfl
  | [a] =>
    apply B.ev.injective
    change (originalLHChart43 X h₀ B).r ((originalLHChart43 X h₀ B).raw [a]) = B.ev (B.raw.m [a])
    exact ((originalLHChart43 X h₀ B).raw_one a).trans (by
      simpa only [B.ev_single] using (B.unary a).symm)
  | [a,b] =>
    apply B.ev.injective
    change (originalLHChart43 X h₀ B).r ((originalLHChart43 X h₀ B).raw [a,b]) = B.ev (B.raw.m [a,b])
    exact ((originalLHChart43 X h₀ B).raw_two a b).trans (by
      simpa only [B.ev_single, originalLHWeight43] using (B.binary a b).symm)
  | _ :: _ :: _ :: _ => rfl

theorem originalLHRawBar43 :
    (originalLHChart43 X h₀ B).differential = (B.model (canonicalAug X)).b := by
  change insertionBar (originalLHChart43 X h₀ B).w (originalLHChart43 X h₀ B).raw =
    insertionBar B.g B.raw.m
  rw [show (originalLHChart43 X h₀ B).w = B.g from funext (originalLHWeight43 X h₀ B),
    show (originalLHChart43 X h₀ B).raw = B.raw.m from funext (originalLHOperations43 X h₀ B)]

variable (F : Anchor.Local.Fibre (originalLHChart43 X h₀ B))

private theorem originalLHNonpos43 (a : F.frame.I) : F.frame.wt a ≤ -1 := by
  by_contra hn
  have hp : 0 < F.frame.wt a + 1 := by omega
  obtain ⟨v, hv⟩ := F.grade a
  have vz : v = 0 := by
    obtain ⟨c,rfl⟩ := (At.boundaries X.D.W X.D.d (F.frame.wt a + 1)).mkQ_surjective v
    have cv : c.val ∈ X.D.W (F.frame.wt a + 1) := c.property.1
    rw [X.nonpos _ hp, Submodule.mem_bot] at cv
    have cz : c = 0 := Subtype.ext cv
    rw [cz, map_zero]
  have nul : (Finsupp.single a (1:k)) = 0 := by
    apply F.frame.mark.injective
    rw [hv, vz, DFinsupp.single_zero, map_zero]
  have atA := congrArg (fun v : F.frame.I →₀ k => v a) nul
  exact (one_ne_zero : (1:k) ≠ 0) (by
    simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using atA)

def originalLHMinimal43 : Model k F.frame.I (X.Trunc 0) where
  g := F.frame.wt
  u := F.frame.unit
  m := F.m
  proj := (B.model (canonicalAug X)).proj.comp (unary F.up.f)
  nonpos := originalLHNonpos43 X h₀ B F
  grade w _ := F.minimal.grade w
  unitGrade := F.unit.degree
  unitUnary := F.unit.closed
  unitLeft := F.unit.left
  unitRight := F.unit.right
  unitHigher := F.unit.higher
  projUnit := by
    change (B.model (canonicalAug X)).proj (unary F.up.f (Finsupp.single F.frame.unit 1)) = 1
    rw [unary_single, F.up.strict.unit]
    exact (B.model (canonicalAug X)).projUnit
  projGrade a ha := by
    change (B.model (canonicalAug X)).proj (unary F.up.f (Finsupp.single a 1)) = 0
    rw [unary_single]
    apply (B.model (canonicalAug X)).proj_kill
    intro j hj
    change B.g j ≠ -1
    have hg : B.g j = F.frame.wt a := by
      simpa only [originalLHWeight43, degree, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] using (F.up.grade [a] (by simp) j hj)
    exact fun e => ha (hg.symm.trans e)
  projUnary a := by rw [F.minimal.unary a, map_zero]
  projPair a b ha _ := by
    change (canonicalAug X).π (B.ev (unary F.up.f (F.m [a,b]))) =
      -((canonicalAug X).π (B.ev (unary F.up.f (Finsupp.single a 1))) *
        (canonicalAug X).π (B.ev (unary F.up.f (Finsupp.single b 1))))
    simpa only [unary_single] using fibreUpProjPair51 F (canonicalAug X) a b ha
  square := ContactDescent.Small.Minimal.full F.frame.wt F.m F.minimal

def originalLHTransition43 : Transition (originalLHMinimal43 X h₀ B F) (B.model (canonicalAug X)) where
  f := F.up.f
  grade := by
    intro w hw b hb
    change B.g b = degree F.frame.wt w
    exact (originalLHWeight43 X h₀ B b).symm.trans (F.up.grade w hw b hb)
  strict := F.up.strict
  id0 a _ := by
    change (B.model (canonicalAug X)).proj (F.up.f [a]) =
      (B.model (canonicalAug X)).proj (unary F.up.f (Finsupp.single a 1))
    rw [unary_single]
  amap := by
    change (B.model (canonicalAug X)).b.comp (expand F.up.f) =
      (expand F.up.f).comp (insertionBar F.frame.wt F.m)
    rw [← originalLHRawBar43 X h₀ B, ← F.bar]
    exact F.up.chain.symm

/-- The source projection is not just some isomorphism onto the same ring:
on each original H⁰-class it is the distinguished quotient map. -/
theorem originalLHReadsMarkedH043 (z : H X.D 0) :
    (originalLHMinimal43 X h₀ B F).proj (F.frame.mark.symm (DFinsupp.single 0 z)) = baseLabel X z := by
  change (canonicalAug X).π ((originalLHChart43 X h₀ B).r
    (unary F.up.f (F.frame.mark.symm (DFinsupp.single 0 z)))) = _
  rw [fibreUpSectionValue51 F 0 z]
  exact (baseLabel_mk X (F.up.s 0 z)).symm.trans (congrArg (baseLabel X) (F.up.mark 0 z))

theorem originalLHTotalQi43 :
    Function.Bijective (Unary.onH ((originalLHMinimal43 X h₀ B F).d₁_unary
      (B.model (canonicalAug X)) (originalLHTransition43 X h₀ B F).amap)) := by
  let U := B.model (canonicalAug X)
  have hm : (originalLHMinimal43 X h₀ B F).d₁ = 0 := by
    apply HHBarMap.ext_letter
    intro a
    change unary F.m (Finsupp.single a 1) = 0
    rw [unary_single, F.minimal.unary]
  have evald (z : Letters k B.I) : B.ev (U.d₁ z) = -X.D.d (B.ev z) := by
    change B.ev ((B.model (canonicalAug X)).d₁ z) = _
    rw [B.unary_d (canonicalAug X), LinearMap.neg_apply, map_neg, B.ev_d]
  apply (Unary.bijective_iff _).mpr
  apply (Unary.minimal_iff hm).mpr
  constructor
  · intro x y e
    change unary F.up.f x = U.d₁ y at e
    apply fibreUpReflectsBoundary51 F x (-B.ev y)
    change B.ev (unary F.up.f x) = X.D.d (-B.ev y)
    rw [e, evald, map_neg]
  · intro y hy
    change U.d₁ y = 0 at hy
    have dh : X.D.d (B.ev y) = 0 := by
      apply neg_eq_zero.mp
      exact (evald y).symm.trans ((congrArg B.ev hy).trans (map_zero _))
    obtain ⟨x,a,ha⟩ := fibreUpCoversCycles51 F (B.ev y) dh
    refine ⟨x,B.ev.symm (-a),?_⟩
    let up : Letters k F.frame.I →ₗ[k] Letters k B.I := unary (originalLHTransition43 X h₀ B F).f
    change up x + U.d₁ (B.ev.symm (-a)) = y
    apply B.ev.injective
    rw [map_add, evald, LinearEquiv.apply_symm_apply, map_neg, neg_neg]
    exact ha

/-- One invocation of the named field-level transfer on this X supplies exactly
the minimal comparison and zero coordinates of relativePostnikov. -/
theorem originalLHOnNegative43 (h : Nontrivial (H X.D 0)) (lh : Anchor.Local.LHInput k) :
    letI : Nontrivial X.D.T := originalNontrivial43 X h
    ∃ (J : Type u) (E : Model k J (X.Trunc 0)) (t : Transition E (originalWordModel X)),
      (∀ a, E.m [a] = 0) ∧
      Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap)) ∧
      Function.Bijective E.zeroCoordinates := by
  letI : Nontrivial X.D.T := originalNontrivial43 X h
  let B₀ := HomBasis.choose X.D
  let F₀ := originalLHFibre43 X h B₀ lh
  let E := originalLHMinimal43 X h B₀ F₀
  let t : Transition E (originalWordModel X) := originalLHTransition43 X h B₀ F₀
  have m : ∀ a, E.m [a] = 0 := F₀.minimal.unary
  have qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap)) :=
    originalLHTotalQi43 X h B₀ F₀
  exact ⟨F₀.frame.I, E, t, m, qi, originalCoordinates X t m qi⟩

#print axioms originalLHFibre43
#print axioms originalLHMinimal43
#print axioms originalLHTransition43
#print axioms originalLHReadsMarkedH043
#print axioms originalLHTotalQi43
#print axioms originalLHOnNegative43

end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
