import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicStrictHZeroRetraction31

/-! A pair of explicit original H⁰ classes whose actual product is one
gives a strict signed homotopy retraction. No large category projection
map is unfolded in this comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open DiagonalClasses (cls)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsStrictClass_comp31 (f : A ⟶ B) (g : B ⟶ C) :
    Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=C) (f ≫ g)) =
      (actualKoszulFiniteProjectiveCohsTable31 F).comp (zero_add (0:ℤ))
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=B) (B:=C) g))
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)) := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let x : L.ZMap A B 0 := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  let y : L.ZMap B C 0 := actualCohsFoldSourceStrictCycle31 (A:=B) (B:=C) g
  let z : L.ZMap A C 0 := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=C) (f ≫ g)
  have h : z = L.zcomp (zero_add (0:ℤ)) y x := actualKoszulCohsSourceStrictCycle_comp31 f g
  have h' := (Table.comp_cls L (zero_add (0:ℤ)) y x).symm
  exact (congrArg (cls (L.hom A C) 0) h).trans h'

theorem actualKoszulCohsStrictClass_id31 (A : actualKoszulFiniteProjectiveObj31 F) :
    Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=A) (𝟙 A)) =
      (actualKoszulFiniteProjectiveCohsTable31 F).ident A := rfl

theorem actualKoszulCohs_acyclic_of_nativeClassRetraction31
    (f : (actualKoszulFiniteProjectiveCohsTable31 F).Hom A B 0)
    (g : (actualKoszulFiniteProjectiveCohsTable31 F).Hom B A 0)
    (h : (actualKoszulFiniteProjectiveCohsTable31 F).comp (zero_add (0:ℤ)) g f =
      (actualKoszulFiniteProjectiveCohsTable31 F).ident A)
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain := by
  obtain ⟨f₀,ef⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B) f
  obtain ⟨g₀,eg⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=B) (B:=A) g
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  have ef' : Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f₀) = f := ef
  have eg' : Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=B) (B:=A) g₀) = g := eg
  let m : L.Hom B A 0 → L.Hom A B 0 → L.Hom A A 0 := L.comp (zero_add (0:ℤ))
  have hh : Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=A) (f₀ ≫ g₀)) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=A) (𝟙 A)) :=
    (actualKoszulCohsStrictClass_comp31 f₀ g₀).trans
      ((congrArg₂ m eg' ef').trans (h.trans (actualKoszulCohsStrictClass_id31 A).symm))
  exact actualKoszulCohs_acyclic_of_strictHZeroRetraction31 f₀ g₀ hh hB

#print axioms actualKoszulCohsStrictClass_comp31
#print axioms actualKoszulCohsStrictClass_id31
#print axioms actualKoszulCohs_acyclic_of_nativeClassRetraction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
