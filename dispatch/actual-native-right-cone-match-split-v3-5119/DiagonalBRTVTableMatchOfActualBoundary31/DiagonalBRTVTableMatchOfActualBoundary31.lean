import HigherReconstruction.DiagonalEnhancementAction
import HigherReconstruction.DiagonalBRTVRightTwoCellBoundaryDetect31

/-! Two actual null-homotopies give a Match in any original Table.
The endpoint and quotient computations stay generic and are not
repeated while elaborating a large concrete right-module table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls_eq)
open DiagonalTower (twoCellDAt31)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y : S}

theorem tableBoundaryOfDAt31 {i j : ℤ} (e : i+1=j) (C : DiagonalTower.Cochain.{u,v} k)
    (x : C.X j) (b : C.X i) (h : twoCellDAt31 C e b = x) :
    x ∈ DiagonalEnriched.boundaries C j := by
  subst j
  exact (DiagonalEnriched.boundary_at _).mpr ⟨b,h⟩

def matchOfActualBoundary31 (f : L.ZMap X Y 0) (g : L.ZMap Y X 0)
    (hX : L.m (zero_add (0:ℤ)) g.val f.val - L.id X ∈ DiagonalEnriched.boundaries (L.hom X X) 0)
    (hY : L.m (zero_add (0:ℤ)) f.val g.val - L.id Y ∈ DiagonalEnriched.boundaries (L.hom Y Y) 0) :
    L.Match X Y where
  f := f
  g := g
  gf := by
    simp only [degreeZero,comp_cls,ident]
    exact (cls_eq _ _).mpr hX
  fg := by
    simp only [degreeZero,comp_cls,ident]
    exact (cls_eq _ _).mpr hY

#print axioms tableBoundaryOfDAt31
#print axioms matchOfActualBoundary31
end HigherReconstruction.PointRecovery.Morita.Table
end
