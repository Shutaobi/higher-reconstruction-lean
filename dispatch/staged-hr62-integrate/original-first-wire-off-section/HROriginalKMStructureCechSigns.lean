import HROriginalKMAffineOpenStructureSections

/-! Coordinate ring isomorphisms preserve precisely the signed
additive Čech maps: d0 = right - left, d1 = BD - AD + AB. -/
open CategoryTheory
noncomputable section
namespace HigherReconstruction.HROriginalKMStructureCechSigns
universe u
variable {A B C R S T : CommRingCat.{u}}

theorem structuralCech_signed_d0 (eA : A ⟶ R) (eB : B ⟶ S) (eC : C ⟶ T)
    (l : A ⟶ C) (r : B ⟶ C) (l' : R ⟶ T) (r' : S ⟶ T)
    (hl : l ≫ eC = eA ≫ l') (hr : r ≫ eC = eB ≫ r') (x : A) (y : B) :
    eC.hom (r.hom y - l.hom x) = r'.hom (eB.hom y) - l'.hom (eA.hom x) := by
  have hl' : eC.hom (l.hom x) = l'.hom (eA.hom x) := congrArg (fun m : A ⟶ T => m.hom x) hl
  have hr' : eC.hom (r.hom y) = r'.hom (eB.hom y) := congrArg (fun m : B ⟶ T => m.hom y) hr
  rw [eC.hom.map_sub,hl',hr']

theorem structuralCech_signed_d1 {D W : CommRingCat.{u}}
    (eAB : A ⟶ R) (eAD : B ⟶ S) (eBD : C ⟶ T) (eD : D ⟶ W)
    (ab : A ⟶ D) (ad : B ⟶ D) (bd : C ⟶ D) (ab' : R ⟶ W) (ad' : S ⟶ W) (bd' : T ⟶ W)
    (hab : ab ≫ eD = eAB ≫ ab') (had : ad ≫ eD = eAD ≫ ad')
    (hbd : bd ≫ eD = eBD ≫ bd') (x : A) (y : B) (z : C) :
    eD.hom (bd.hom z - ad.hom y + ab.hom x) =
      bd'.hom (eBD.hom z) - ad'.hom (eAD.hom y) + ab'.hom (eAB.hom x) := by
  have e₀ : eD.hom (ab.hom x) = ab'.hom (eAB.hom x) := congrArg (fun m : A ⟶ W => m.hom x) hab
  have e₁ : eD.hom (ad.hom y) = ad'.hom (eAD.hom y) := congrArg (fun m : B ⟶ W => m.hom y) had
  have e₂ : eD.hom (bd.hom z) = bd'.hom (eBD.hom z) := congrArg (fun m : C ⟶ W => m.hom z) hbd
  rw [eD.hom.map_add,eD.hom.map_sub,e₀,e₁,e₂]

#print axioms structuralCech_signed_d0
#print axioms structuralCech_signed_d1
end HigherReconstruction.HROriginalKMStructureCechSigns
