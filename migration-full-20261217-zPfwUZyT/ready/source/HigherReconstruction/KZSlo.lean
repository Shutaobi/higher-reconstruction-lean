import HigherReconstruction.KZTrace

/-! Transport only along equality of the two literal slot objects.
No abstract equivalence of endomorphism spaces is substituted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation HHBarMap
open HHPrimitive HHPrimitive.COS
open scoped Classical
universe u v
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5250
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T) (i : Slot.{u})


open HHPrimitive.Anchor
variable {y : D.Obj} {X : Live k}

def slotPath (e : S.labels.obj i = y) (p : COS.Zigzag X.val (Assemble.dg (D.dg.atLabel y))) :
    COS.Zigzag X.val (S.liveEnd i).val := by
  subst y
  exact p

def atSlot (e : S.labels.obj i = y) (n : ℤ) (x : D.dg.Hom y y n) :
    Letters k (S.Cut i) := by
  subst y
  exact S.cornerRow i n x

theorem original (eq : S.labels.obj i = y) (Q : Frame X)
    (q : COS.Zigzag X.val (Assemble.dg (D.dg.atLabel y))) (j : Q.I) (n : ℤ) (x : COS.H X.val n)
    (src : Q.mark (Finsupp.single j 1) = DFinsupp.single n x) :
    S.selected i Q (S.slotPath (X:=X) i eq q) (Finsupp.single j 1) =
      S.atSlot i eq n (Assemble.readPath D.dg y q n x) := by
  subst y
  exact S.selected_single i Q q j n x src

#print axioms slotPath
#print axioms atSlot
#print axioms original
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end

