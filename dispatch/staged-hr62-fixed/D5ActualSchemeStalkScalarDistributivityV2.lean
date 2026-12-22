import D5ActualSchemeStalkScalarUnitZero

/-! Distributivity and associativity of the exact germ action, using
one true neighborhood for each calculation. The same stalks and
original actions are used on both sides. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

local notation "SAct" => nativeActualSchemeModuleStalkScalarOperation
local notation "sRead" => nativeActualSchemeModuleStalkScalarOperation_reads

theorem nativeActualSchemeModuleStalkScalarOperation_add_smul (M : X.Modules) (x : X)
    (a b : X.presheaf.stalk x) (z : TopCat.Presheaf.stalk M.val.presheaf x) :
    SAct M x (a + b) z = SAct M x a z + SAct M x b z := by
  obtain ⟨V, hx, r, s, m, _, hr, hs, hm, _⟩ :=
    nativeActualSchemeStalkScalarRepresentatives_pair M x a b z z
  let f := nativeActualSchemeRingGerm hx
  let g := nativeActualSchemeAdditiveGerm M hx
  have hdr : f (r+s) = a+b := (map_add f r s).trans
    (congrArg₂ (fun v w : X.presheaf.stalk x => v+w) hr hs)
  have h₀ : SAct M x a z = g (r • m) := sRead M hx hr hm
  have h₁ : SAct M x b z = g (s • m) := sRead M hx hs hm
  calc
    _ = g ((r+s) • m) := sRead M hx hdr hm
    _ = g (r • m) + g (s • m) := (congrArg g (add_smul r s m)).trans (map_add g _ _)
    _ = _ := congrArg₂ (fun v w : TopCat.Presheaf.stalk M.val.presheaf x => v+w) h₀.symm h₁.symm

theorem nativeActualSchemeModuleStalkScalarOperation_smul_add (M : X.Modules) (x : X)
    (a : X.presheaf.stalk x) (z w : TopCat.Presheaf.stalk M.val.presheaf x) :
    SAct M x a (z + w) = SAct M x a z + SAct M x a w := by
  obtain ⟨V, hx, r, _, m, n, hr, _, hm, hn⟩ :=
    nativeActualSchemeStalkScalarRepresentatives_pair M x a a z w
  let g := nativeActualSchemeAdditiveGerm M hx
  have hdm : g (m+n) = z+w := (map_add g m n).trans
    (congrArg₂ (fun v w : TopCat.Presheaf.stalk M.val.presheaf x => v+w) hm hn)
  have h₀ : SAct M x a z = g (r • m) := sRead M hx hr hm
  have h₁ : SAct M x a w = g (r • n) := sRead M hx hr hn
  calc
    _ = g (r • (m+n)) := sRead M hx hr hdm
    _ = g (r • m) + g (r • n) := (congrArg g (smul_add r m n)).trans (map_add g _ _)
    _ = _ := congrArg₂ (fun v w : TopCat.Presheaf.stalk M.val.presheaf x => v+w) h₀.symm h₁.symm

theorem nativeActualSchemeModuleStalkScalarOperation_mul_smul (M : X.Modules) (x : X)
    (a b : X.presheaf.stalk x) (z : TopCat.Presheaf.stalk M.val.presheaf x) :
    SAct M x (a * b) z = SAct M x a (SAct M x b z) := by
  obtain ⟨V, hx, r, s, m, _, hr, hs, hm, _⟩ :=
    nativeActualSchemeStalkScalarRepresentatives_pair M x a b z z
  let f := nativeActualSchemeRingGerm hx
  let g := nativeActualSchemeAdditiveGerm M hx
  have hpr : f (r*s) = a*b := (map_mul f r s).trans
    (congrArg₂ (fun v w : X.presheaf.stalk x => v*w) hr hs)
  have h₁ : SAct M x b z = g (s • m) := sRead M hx hs hm
  calc
    _ = g ((r*s) • m) := sRead M hx hpr hm
    _ = g (r • (s • m)) := congrArg g (mul_smul r s m)
    _ = _ := (sRead M hx hr h₁.symm).symm

#print axioms nativeActualSchemeModuleStalkScalarOperation_add_smul
#print axioms nativeActualSchemeModuleStalkScalarOperation_smul_add
#print axioms nativeActualSchemeModuleStalkScalarOperation_mul_smul
end HigherReconstruction.D5ActualAffine
end
