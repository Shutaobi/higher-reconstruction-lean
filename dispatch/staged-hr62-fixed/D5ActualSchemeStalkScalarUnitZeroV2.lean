import D5ActualSchemeStalkScalarRepresentativePair

/-! The actual stalk scalar action read at chosen native germs,
and the unit and zero laws before installing a Module dictionary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

local notation "SAct" => nativeActualSchemeModuleStalkScalarOperation

theorem nativeActualSchemeModuleStalkScalarOperation_reads
    (M : X.Modules) {V : X.Opens} {x : X} (hx : x ∈ V)
    {a : X.presheaf.stalk x} {z : TopCat.Presheaf.stalk M.val.presheaf x}
    {r : chartRing V} {m : chartSections V M}
    (ha : nativeActualSchemeRingGerm hx r = a)
    (hz : nativeActualSchemeAdditiveGerm M hx m = z) :
    SAct M x a z = nativeActualSchemeAdditiveGerm M hx (r • m) :=
  (congrArg₂ (SAct M x) ha.symm hz.symm).trans
    (nativeActualSchemeModuleStalkScalarOperation_germ M x V hx r m)

theorem nativeActualSchemeModuleStalkScalarOperation_one (M : X.Modules) (x : X)
    (z : TopCat.Presheaf.stalk M.val.presheaf x) : SAct M x 1 z = z := by
  obtain ⟨p⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x (1 : X.presheaf.stalk x) z
  let f := nativeActualSchemeRingGerm p.mem
  let g := nativeActualSchemeAdditiveGerm M p.mem
  have h : SAct M x 1 z = g ((1 : chartRing p.W) • p.m) :=
    nativeActualSchemeModuleStalkScalarOperation_reads M p.mem (map_one f) p.reads_m
  exact h.trans ((congrArg g (one_smul (chartRing p.W) p.m)).trans p.reads_m)

theorem nativeActualSchemeModuleStalkScalarOperation_zero (M : X.Modules) (x : X)
    (z : TopCat.Presheaf.stalk M.val.presheaf x) : SAct M x 0 z = 0 := by
  obtain ⟨p⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x (0 : X.presheaf.stalk x) z
  let f := nativeActualSchemeRingGerm p.mem
  let g := nativeActualSchemeAdditiveGerm M p.mem
  have h : SAct M x 0 z = g ((0 : chartRing p.W) • p.m) :=
    nativeActualSchemeModuleStalkScalarOperation_reads M p.mem (map_zero f) p.reads_m
  exact h.trans ((congrArg g (zero_smul (chartRing p.W) p.m)).trans (map_zero g))

theorem nativeActualSchemeModuleStalkScalarOperation_smul_zero (M : X.Modules) (x : X)
    (a : X.presheaf.stalk x) : SAct M x a 0 = 0 := by
  obtain ⟨p⟩ := nativeActualSchemeStalkScalarRepresentative_exists M x a (0 : TopCat.Presheaf.stalk M.val.presheaf x)
  let g := nativeActualSchemeAdditiveGerm M p.mem
  have h : SAct M x a 0 = g (p.r • (0 : chartSections p.W M)) :=
    nativeActualSchemeModuleStalkScalarOperation_reads M p.mem p.reads_r (map_zero g)
  exact h.trans ((congrArg g (smul_zero p.r)).trans (map_zero g))

#print axioms nativeActualSchemeModuleStalkScalarOperation_reads
#print axioms nativeActualSchemeModuleStalkScalarOperation_one
#print axioms nativeActualSchemeModuleStalkScalarOperation_zero
#print axioms nativeActualSchemeModuleStalkScalarOperation_smul_zero
end HigherReconstruction.D5ActualAffine
end
