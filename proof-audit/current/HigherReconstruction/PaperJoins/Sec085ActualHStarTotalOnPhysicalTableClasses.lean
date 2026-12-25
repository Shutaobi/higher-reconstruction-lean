import HigherReconstruction.PaperJoins.Sec085ActualStrictDGToEntireOldChains
import HigherReconstruction.PaperJoins.Sec085ActualHStarFunctorForcedByGenuineChain
import HigherReconstruction.DiagonalPeriodFunctor
import HigherReconstruction.DiagonalBRTVConvention

/-! The old H* map forced by the separated raw display agrees on
every actual homogeneous table class, with the literal supplied
strict table map. This is needed before using the genuine three-arrow
Test transport on the old native category. No old H* functor, triangle
action or regular coefficient map is supplied. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (onH onH_cls exacts)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {f : O → U}
  (A : DG k C) (L : DG k D) (g : A.chain.table.StrictConeFunctor31 L.chain.table f)
  (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))
private abbrev actualRawPhysicalLiftForClass85 :=
  actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g

theorem actualRawLiftRestrictedOnPhysicalCochains85 (X Y : O) (n : ℤ)
    (x : (A.chain.table.hom X Y).X n) :
    (((actualRawPhysicalLiftForClass85 A L g).restricted X Y).app n x) = (g.map X Y).app n x := by
  apply Subtype.ext
  exact actualStrictTableTotalHomMapOnSummand85 (A:=A.chain) (D:=L.chain) g X Y n x

theorem actualRawLiftRestrictedOnPhysicalClass85 (X Y : O) (n : ℤ)
    (a : A.chain.table.Hom X Y n) :
    onH ((actualRawPhysicalLiftForClass85 A L g).restricted X Y) n a = onH (g.map X Y) n a := by
  obtain ⟨x,rfl⟩ := (exacts (A.chain.table.hom X Y) n).mkQ_surjective a
  let g₀ := (actualRawPhysicalLiftForClass85 A L g).restricted X Y
  let g₁ := g.map X Y
  have hx : DiagonalClasses.onCycles g₀ n x = DiagonalClasses.onCycles g₁ n x :=
    Subtype.ext (actualRawLiftRestrictedOnPhysicalCochains85 A L g X Y n x.val)
  exact (onH_cls g₀ x).trans
    ((congrArg (fun z => (exacts (L.chain.table.hom (f X) (f Y)) n).mkQ z) hx).trans
      (onH_cls g₁ x).symm)

theorem actualHStarTotalOnPhysicalTableClass85 (X Y : O) (n : ℤ)
    (a : A.chain.table.Hom X Y n) :
    actualHStarTotalOfOriginalChain85 A.withRawVacantTriangles85 L (actualRawPhysicalLiftForClass85 A L g) span X Y (A.gradeClass X Y n a).val =
      (L.gradeClass (f X) (f Y) n (onH (g.map X Y) n a)).val := by
  change actualHStarTotalOfOriginalChain85 A.withRawVacantTriangles85 L (actualRawPhysicalLiftForClass85 A L g) span X Y
    (A.cohom X Y n (A.chain.changeH X Y n a)).val =
    (L.cohom (f X) (f Y) n (L.chain.changeH (f X) (f Y) n (onH (g.map X Y) n a))).val
  let t := actualRawPhysicalLiftForClass85 A L g
  let h : (A.withRawVacantTriangles85).chain.H X Y n := A.chain.changeH X Y n a
  calc
    _ = (L.cohom (f X) (f Y) n (t.onH X Y n h)).val :=
      actualHStarTotalOnClass85 A.withRawVacantTriangles85 L t span X Y n h
    _ = (L.cohom (f X) (f Y) n (L.chain.changeH (f X) (f Y) n
        (onH (t.restricted X Y) n a))).val :=
      congrArg (fun z => (L.cohom (f X) (f Y) n z).val)
        (t.change_natural X Y n a).symm
    _ = _ := congrArg (fun z => (L.cohom (f X) (f Y) n
        (L.chain.changeH (f X) (f Y) n z)).val)
      (actualRawLiftRestrictedOnPhysicalClass85 A L g X Y n a)

#print axioms actualRawLiftRestrictedOnPhysicalCochains85
#print axioms actualRawLiftRestrictedOnPhysicalClass85
#print axioms actualHStarTotalOnPhysicalTableClass85
end HigherReconstruction.Periodic.Cat
end
