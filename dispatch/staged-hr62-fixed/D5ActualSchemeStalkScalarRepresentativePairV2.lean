import D5ActualSchemeModuleStalkScalarOperation

/-! Literal common-neighborhood representatives for two scalars and
two sections of the same original module. Scalar and additive germs
are named with their actual bundled carriers for the algebra checks. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

abbrev nativeActualSchemeRingGerm {V : X.Opens} {x : X} (hx : x ∈ V) :
    chartRing V →+* X.presheaf.stalk x :=
  (X.presheaf.germ V x hx).hom

abbrev nativeActualSchemeAdditiveGerm (M : X.Modules) {V : X.Opens} {x : X} (hx : x ∈ V) :
    chartSections V M →+ TopCat.Presheaf.stalk M.val.presheaf x :=
  (TopCat.Presheaf.germ M.val.presheaf V x hx).hom

theorem nativeActualSchemeStalkScalarRepresentatives_pair (M : X.Modules) (x : X)
    (a b : X.presheaf.stalk x) (z w : TopCat.Presheaf.stalk M.val.presheaf x) :
    ∃ (V : X.Opens) (hx : x ∈ V) (r s : chartRing V) (m n : chartSections V M),
      nativeActualSchemeRingGerm hx r = a ∧ nativeActualSchemeRingGerm hx s = b ∧
        nativeActualSchemeAdditiveGerm M hx m = z ∧ nativeActualSchemeAdditiveGerm M hx n = w := by
  obtain ⟨p⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x a z
  obtain ⟨q⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x b w
  let V := p.W ⊓ q.W
  let hx : x ∈ V := ⟨p.mem, q.mem⟩
  let i : V ⟶ p.W := homOfLE inf_le_left
  let j : V ⟶ q.W := homOfLE inf_le_right
  exact ⟨V, hx, (X.presheaf.map i.op).hom p.r, (X.presheaf.map j.op).hom q.r,
    M.val.presheaf.map i.op p.m, M.val.presheaf.map j.op q.m,
    (TopCat.Presheaf.germ_res_apply X.presheaf i x hx p.r).trans p.reads_r,
    (TopCat.Presheaf.germ_res_apply X.presheaf j x hx q.r).trans q.reads_r,
    (TopCat.Presheaf.germ_res_apply M.val.presheaf i x hx p.m).trans p.reads_m,
    (TopCat.Presheaf.germ_res_apply M.val.presheaf j x hx q.m).trans q.reads_m⟩

#print axioms nativeActualSchemeRingGerm
#print axioms nativeActualSchemeAdditiveGerm
#print axioms nativeActualSchemeStalkScalarRepresentatives_pair
end HigherReconstruction.D5ActualAffine
end
