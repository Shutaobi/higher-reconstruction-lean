import HigherReconstruction.DiagonalWalkTransfer

/-!
# Literal categorical Hochschild restriction on classes

This is the degree-zero part of the strict full-subcategory restriction in
Keller, Derived invariance of higher structures on the Hochschild complex,
§4.3. It uses the actual signed multi-object words and their coboundaries.
No bijectivity, dense-generator statement, or triangular-graph equivalence
on Hochschild cohomology is assumed or concluded here.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {F : L.Embedding M}

set_option maxHeartbeats 450000
set_option maxRecDepth 5000

/-- The actual pullback of a witness to equality in ordinary categorical
HH⁰ remains a witness, including the empty and all mixed composable words. -/
theorem Cohomologous.restrict {c e : Cycle M 0}
    (q : Total F) (h : Cohomologous c e) :
    Cohomologous (Cycle.restrict q c) (Cycle.restrict q e) := by
  obtain ⟨b, hb, eq⟩ := h
  have fit : Fits F (pull q b) b := pull_fits q b
  refine ⟨pull q b, fit.linear q hb, ?_⟩
  intro x y n w wd
  have wd₀ : w.deg + 0 = n+1 := by omega
  have wd₁ : w.deg + (-1) + 1 = n+1 := congrArg (·+1) wd
  have mapped : (w.map F).deg + (-1) = n := by
    rw [deg_map]
    exact wd
  apply (q x y (n+1)).injective
  calc
    F.push x y (n+1)
        ((Cycle.restrict q c).terms w wd₀ - (Cycle.restrict q e).terms w wd₀) =
        c.terms (w.map F) (n:=n+1) (by omega) -
          e.terms (w.map F) (n:=n+1) (by omega) := by
      rw [map_sub, Cycle.restrict_eq q c w wd₀, Cycle.restrict_eq q e w wd₀]
    _ = (M.hom (F.obj x) (F.obj y)).d n (b (w.map F) mapped) -
        rhs b (w.map F) (congrArg (·+1) mapped) :=
      eq (w.map F) mapped
    _ = F.push x y (n+1)
        ((L.hom x y).d n (pull q b w wd) -
          rhs (pull q b) w wd₁) := by
      rw [map_sub, deriv_map, fit w wd, fit.map_rhs w wd₁]

#print axioms Cohomologous.restrict
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk

universe u v w a r s
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T} {F : L.Embedding M}
  (P : Model.{u,v,w,r} L) (Q : Model.{u,v,a,s} M) (q : Total F)

set_option maxHeartbeats 450000
set_option maxRecDepth 5000

namespace Model

/-- The class map of the literal cochain restriction in shifted degree −1.
It uses only the ordinary Hochschild class presentation, not a supplied
FullMap, and the next theorem makes the choice of representative irrelevant. -/
def restrictClass0 (x : Q.groups.X (-1)) : P.groups.X (-1) :=
  P.cls (Cycle.restrict q (Classical.choose (Q.onto x)))

theorem restrictClass0_cls (c : Cycle M 0) :
    P.restrictClass0 Q q (Q.cls c) = P.cls (Cycle.restrict q c) := by
  unfold restrictClass0
  apply (P.exactness _ _).mpr
  apply Cohomologous.restrict q
  exact (Q.exactness _ _).mp (Classical.choose_spec (Q.onto (Q.cls c)))

theorem restrictClass0_unique (g : Q.groups.X (-1) → P.groups.X (-1))
    (h : ∀ c : Cycle M 0, g (Q.cls c) = P.cls (Cycle.restrict q c)) :
    g = P.restrictClass0 Q q := by
  funext x
  obtain ⟨c, rfl⟩ := Q.onto x
  rw [h c, P.restrictClass0_cls Q q c]

#print axioms restrictClass0
#print axioms restrictClass0_cls
#print axioms restrictClass0_unique
end Model

namespace FullMap

/-- The degree-zero component of any later Keller transfer must be this
same concrete class map. Nothing here asserts invertibility. -/
theorem exact_class0 (G : FullMap F q P Q) (x : Q.groups.X (-1)) :
    G.run.run (-1) x = P.restrictClass0 Q q x := by
  obtain ⟨c, rfl⟩ := Q.onto x
  rw [G.induces, P.restrictClass0_cls Q q c]

#print axioms exact_class0
end FullMap
end HigherReconstruction.PointRecovery.Morita.Hoch
end

