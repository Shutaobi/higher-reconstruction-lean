import HigherReconstruction.PaperJoins.Sec085ActualHStarTotalOnPhysicalTableClasses
import HigherReconstruction.PaperJoins.Sec085PhysicalStrictToOldRoofOnUnmodifiedEndpoints
import HigherReconstruction.DiagonalPeriodMatch

/-! A physically quasi-equivalent left dg leg remains a genuine old
quasi-equivalent leg through the separately chosen raw-vacant middle.
No result about an arbitrary graded F or the eventual reconstruction
is assumed. Essential surjectivity is read from its actual H⁰
inverse classes, and all Hom cohomologies from the exact physical
chain maps. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (onH)
universe u v w
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {C : HigherReconstruction.Periodic.Cat.{u} O} {D : HigherReconstruction.Periodic.Cat.{u} U}
  [Enriched k C] [Enriched k D] {f : O → U}
  (A : DG k C) (L : DG k D) (g : A.chain.table.StrictConeFunctor31 L.chain.table f)
  (span : ∀ X Y, DirectSum.IsInternal (C.space k X Y))

def actualOldIsoFromPhysicalMatch85 {X Y : U}
    (m : L.chain.table.Match X Y) : D.Iso X Y 0 := by
  let a := L.zeroClass X Y (Table.degreeZero m.f)
  let b := L.zeroClass Y X (Table.degreeZero m.g)
  refine ⟨a.val,b.val,a.property,by simpa only [neg_zero] using b.property,?_,?_⟩
  · calc
      _ = (L.zeroClass X X (L.chain.table.comp (zero_add (0:ℤ))
        (Table.degreeZero m.g) (Table.degreeZero m.f))).val := (L.composeClass _ _).symm
      _ = (L.zeroClass X X (L.chain.table.ident X)).val :=
        congrArg (fun x => (L.zeroClass X X x).val) m.gf
      _ = _ := L.unitClass X
  · calc
      _ = (L.zeroClass Y Y (L.chain.table.comp (zero_add (0:ℤ))
        (Table.degreeZero m.f) (Table.degreeZero m.g))).val := (L.composeClass _ _).symm
      _ = (L.zeroClass Y Y (L.chain.table.ident Y)).val :=
        congrArg (fun x => (L.zeroClass Y Y x).val) m.fg
      _ = _ := L.unitClass Y

theorem actualRawVacantLiftPreservesPhysicalHomQuasi85
    (physical : ∀ X Y : O, ∀ n : ℤ, Function.Bijective (onH (g.map X Y) n))
    (X Y : O) (n : ℤ) :
    Function.Bijective ((actualStrictDGTableLiftFromSeparateRawPresentation85
      (A:=A.chain) (D:=L.chain) g).onH X Y n) := by
  let t := actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g
  have hh (a : A.chain.table.Hom X Y n) :
      t.onH X Y n (A.chain.changeH X Y n a) =
        L.chain.changeH (f X) (f Y) n (onH (g.map X Y) n a) := by
    change t.onH X Y n (A.chain.withRawVacantTriangles85.changeH X Y n a) = _
    exact (t.change_natural X Y n a).symm.trans
      (congrArg (fun x => L.chain.changeH (f X) (f Y) n x)
        (actualRawLiftRestrictedOnPhysicalClass85 A L g X Y n a))
  constructor
  · intro a b e
    obtain ⟨x,rfl⟩ := (A.chain.changeH_bij X Y n).surjective a
    obtain ⟨y,rfl⟩ := (A.chain.changeH_bij X Y n).surjective b
    apply congrArg (A.chain.changeH X Y n)
    apply (physical X Y n).injective
    apply (L.chain.changeH_bij (f X) (f Y) n).injective
    exact (hh x).symm.trans (e.trans (hh y))
  · intro b
    obtain ⟨y,rfl⟩ := (L.chain.changeH_bij (f X) (f Y) n).surjective b
    obtain ⟨x,hx⟩ := (physical X Y n).surjective y
    exact ⟨A.chain.changeH X Y n x,(hh x).trans (congrArg (L.chain.changeH (f X) (f Y) n) hx)⟩

theorem actualRawVacantStrictLegIsQuasiOfPhysical85
    (tri : actualThreeArrowLawOfPhysicalStrictTable85 A L g span)
    (physical : ∀ X Y : O, ∀ n : ℤ, Function.Bijective (onH (g.map X Y) n))
    (dense : ∀ Y : U, ∃ X : O, Nonempty (L.chain.table.Match (f X) Y)) :
    (actualOldStrictFromChainsAndOriginalTriangleLaw85 A.withRawVacantTriangles85 L
      (actualStrictDGTableLiftFromSeparateRawPresentation85 (A:=A.chain) (D:=L.chain) g)
      span tri).Quasi := by
  refine ⟨actualRawVacantLiftPreservesPhysicalHomQuasi85 A L g physical,?_⟩
  intro Y
  obtain ⟨X,⟨m⟩⟩ := dense Y
  exact ⟨X,⟨actualOldIsoFromPhysicalMatch85 L m⟩⟩

#print axioms actualOldIsoFromPhysicalMatch85
#print axioms actualRawVacantLiftPreservesPhysicalHomQuasi85
#print axioms actualRawVacantStrictLegIsQuasiOfPhysical85
end HigherReconstruction.Periodic.Cat
end
