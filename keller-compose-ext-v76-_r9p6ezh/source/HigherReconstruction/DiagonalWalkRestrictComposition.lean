import HigherReconstruction.DiagonalWalkRestrictGradedClass

/-! # Composition of literal categorical Hochschild restrictions
Restricting along two strict full inclusions equals restriction along
their composite, first on every signed word and then on the very same
cohomology classes. No FullMap, inverse, or density theorem is used.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w a b
variable {k : Type u} [Field k] {S : Type w} {T : Type a} {U : Type b}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {N : Table.{u,v,b} k U}
  {F : L.Embedding M} {G : M.Embedding N}

set_option maxHeartbeats 500000
set_option maxRecDepth 5000

theorem total_combine (f : Total F) (g : Total G) : Total (F.combine G) :=
  fun x y n => (g (F.obj x) (F.obj y) n).comp (f x y n)

theorem map_combine (F : L.Embedding M) (G : M.Embedding N)
    {x y : S} (w : Walk L x y) :
    (w.map F).map G = w.map (F.combine G) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      (simp only [map_cons, ih]; rfl)

private theorem cycle_ext_terms {r : ℤ} {c e : Cycle L r}
    (h : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (wd : w.deg+r=n),
      c.terms w wd = e.terms w wd) : c = e := by
  have ht : @Eq (TermsAt L r) (fun {x y n} w wd => c.terms (x:=x) (y:=y) (n:=n) w wd)
      (fun {x y n} w wd => e.terms (x:=x) (y:=y) (n:=n) w wd) := by
    funext x y n w wd
    exact h w wd
  cases c with
  | mk c lc cc =>
    cases e with
    | mk e le ce =>
      let rebuild : TermsAt L r → Prop := fun t =>
        ∀ (hl : Multilinear t) (hc : Closed t),
          (⟨c, lc, cc⟩ : Cycle L r) = ⟨t, hl, hc⟩
      have base : rebuild (fun {x y n} w wd => @c x y n w wd) := by
        intro hl hc
        rfl
      exact (Eq.mp (congrArg rebuild ht) base) le ce

/-- Only degreewise hom-injectivity is used to compare the two
pullbacks; the intermediate word is not replaced by a representative. -/
theorem Cycle.restrict_comp {r : ℤ} (f : Total F) (g : Total G) (c : Cycle N r) :
    Cycle.restrict f (Cycle.restrict g c) = Cycle.restrict (total_combine f g) c := by
  apply cycle_ext_terms
  intro x y n w h
  have hF : (w.map F).deg + r = n := by rwa [deg_map]
  have hFG : ((w.map F).map G).deg + r = n := by rwa [deg_map]
  have hC : (w.map (F.combine G)).deg + r = n := by rwa [deg_map]
  apply (total_combine f g x y n).injective
  calc
    (F.combine G).push x y n ((Cycle.restrict f (Cycle.restrict g c)).terms w h) =
        G.push (F.obj x) (F.obj y) n
          (F.push x y n ((Cycle.restrict f (Cycle.restrict g c)).terms w h)) := rfl
    _ = G.push (F.obj x) (F.obj y) n ((Cycle.restrict g c).terms (w.map F) hF) :=
      congrArg (G.push (F.obj x) (F.obj y) n) (Cycle.restrict_eq f (Cycle.restrict g c) w h)
    _ = c.terms ((w.map F).map G) hFG := Cycle.restrict_eq g c (w.map F) hF
    _ = c.terms (w.map (F.combine G)) hC := term_congr c.terms (map_combine F G w)
    _ = (F.combine G).push x y n ((Cycle.restrict (total_combine f g) c).terms w h) :=
      (Cycle.restrict_eq (total_combine f g) c w h).symm

#print axioms total_combine
#print axioms map_combine
#print axioms Cycle.restrict_comp
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Hoch.GradedPresentation
open Table.Walk
universe u v w a b r s t
variable {k : Type u} [Field k] {S : Type w} {T : Type a} {U : Type b}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {N : Table.{u,v,b} k U}
  {F : L.Embedding M} {G : M.Embedding N}
  {P : Model.{u,v,w,r} L} {Q : Model.{u,v,a,s} M} {R : Model.{u,v,b,t} N}

set_option maxHeartbeats 500000
set_option maxRecDepth 5000

/-- Contravariant composition in every shifted Hochschild degree.
No inverse restriction is constructed by this statement. -/
theorem restrictClass_comp (A : GradedPresentation P) (B : GradedPresentation Q)
    (C : GradedPresentation R) (f : Total F) (g : Total G)
    (p : ℤ) (x : R.groups.X p) :
    A.restrictClass B f p (B.restrictClass C g p x) =
      A.restrictClass C (total_combine f g) p x := by
  obtain ⟨c, rfl⟩ := C.onto p x
  rw [B.restrictClass_cls C g p c,
    A.restrictClass_cls B f p (Cycle.restrict g c),
    A.restrictClass_cls C (total_combine f g) p c,
    Cycle.restrict_comp f g c]

#print axioms restrictClass_comp
end HigherReconstruction.PointRecovery.Morita.Hoch.GradedPresentation
end
