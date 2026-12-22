import HigherReconstruction.DiagonalBRTVNativeSingletonRightSuspensionComp31
import HigherReconstruction.DiagonalBRTVNativeSizedRightMatchOfHomotopies31
import HigherReconstruction.DiagonalBRTVNativeSizedRightSingletonYoneda31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! A genuine original Shift certificate makes the actual original
representable a signed shift of the other literal representable
in H⁰ of the same right-module category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalNativeSizedRight31 NativeSizedDGRight31
open DiagonalClasses (exacts cls_eq)
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {X Y : S}

private theorem singletonRightDAt_comm31 {D E : Cochain.{u,u+1} k}
    (g : Chain D E) {i j : ℤ} (e : i+1=j) (x : D.X i) :
    twoCellDAt31 E e (g.app i x) = g.app j (twoCellDAt31 D e x) := by
  subst j
  exact g.comm i x

private theorem singletonRightDAt_lift31 {D : Cochain.{u,u+1} k}
    {i j : ℤ} (e : i+1=j) (x : D.X j) (h : x ∈ DiagonalEnriched.boundaries D j) :
    ∃ y : D.X i, twoCellDAt31 D e y = x := by
  subst j
  exact (DiagonalEnriched.boundary_at x).mp h

theorem singletonRightSuspensionMatch_of_boundaries31 (f : L.ZMap X Y 1) (g : L.ZMap Y X (-1))
    (x : (L.hom X X).X (-1)) (y : (L.hom Y Y).X (-1))
    (hx : twoCellDAt31 (L.hom X X) (show (-1:ℤ)+1=0 by decide) x =
      L.m (neg_add_cancel (1:ℤ)) g.val f.val - L.id X)
    (hy : twoCellDAt31 (L.hom Y Y) (show (-1:ℤ)+1=0 by decide) y =
      L.m (add_neg_cancel (1:ℤ)) f.val g.val - L.id Y) :
    Nonempty ((sizedRightAllTable31 (singletonRightSource31 L)).Match
      (singletonRightRep31 L X) (singletonRightSuspended31 L Y)) := by
  let C := singletonRightRep31 L X
  let D := singletonRightSuspended31 L Y
  let F : Natural C D := singletonRightSuspendUp31 f
  let G : Natural D C := singletonRightSuspendDown31 g
  let p : (-1:ℤ)+1=0 := by decide
  let row := sizedRightRow31 L X C
  have hC : ∃ z : (maps C C).X (-1), (maps C C).d (-1) z =
      times (zero_add (0:ℤ)) (closedMap G) (closedMap F) - one C := by
    refine ⟨row.app (-1) x,?_⟩
    change twoCellDAt31 (maps C C) p (row.app (-1) x) = _
    have hh : row.app 0 (L.id X) = one C := sizedRight_preservesOne31 L X
    calc
      _ = row.app 0 (twoCellDAt31 (L.hom X X) p x) := singletonRightDAt_comm31 row p x
      _ = _ := by rw [hx,map_sub,hh,← singletonRightSuspendDownUp31 f g]
  have hD : ∃ z : (maps D D).X (-1), (maps D D).d (-1) z =
      times (zero_add (0:ℤ)) (closedMap F) (closedMap G) - one D := by
    refine ⟨-singletonRightSuspendedPost31 y,?_⟩
    change twoCellDAt31 (maps D D) p (-singletonRightSuspendedPost31 y) = _
    have ht := singletonRightSuspendedPost_d31 y
    change twoCellDAt31 (maps D D) p (singletonRightSuspendedPost31 y) =
      -singletonRightSuspendedPost31 (twoCellDAt31 (L.hom Y Y) p y) at ht
    rw [map_neg,ht,neg_neg,hy,singletonRightSuspendedPost_sub31,
      singletonRightSuspendedPost_one31,← singletonRightSuspendUpDown31 f g]
  exact ⟨sizedRightMatchOfHomotopies31 (closedMap F) (closed_d F) (closedMap G) (closed_d G) hC hD⟩

theorem singletonRightSuspensionMatch_of_shift31 (h : L.Shift X Y 1) :
    Nonempty ((sizedRightAllTable31 (singletonRightSource31 L)).Match
      (singletonRightRep31 L X) (singletonRightSuspended31 L Y)) := by
  obtain ⟨f,g,hf,hg⟩ := h
  obtain ⟨f,rfl⟩ := (exacts (L.hom X Y) 1).mkQ_surjective f
  obtain ⟨g,rfl⟩ := (exacts (L.hom Y X) (-1)).mkQ_surjective g
  rw [comp_cls,ident] at hf hg
  let p : (-1:ℤ)+1=0 := by decide
  obtain ⟨x,hx⟩ := singletonRightDAt_lift31 p _ ((cls_eq _ _).mp hf)
  obtain ⟨y,hy⟩ := singletonRightDAt_lift31 p _ ((cls_eq _ _).mp hg)
  exact singletonRightSuspensionMatch_of_boundaries31 f g x y hx hy

#print axioms singletonRightSuspensionMatch_of_boundaries31
#print axioms singletonRightSuspensionMatch_of_shift31
end HigherReconstruction.PointRecovery.Morita.Table
end
