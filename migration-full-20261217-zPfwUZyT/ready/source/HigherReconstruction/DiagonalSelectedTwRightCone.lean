import HigherReconstruction.DiagonalSelectedTwRightShift
import HigherReconstruction.DiagonalConeMapping
import HigherReconstruction.DiagonalOrthogonalRotation
/-! A genuine cone for each prescribed degree-zero cycle in the dg
category of all right modules. The chain-level comparison is bijective
at each degree for every probe, with the second row of degree +1. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600


def natural (f : (all Q).ZMap X Y 0) : Natural X Y where
  atObj i := {
    app n := f.val.val i n n ⟨zero_add n⟩
    comm n x := by
      have h := maps_d (show (maps X Y).X 0 from f.val) i (zero_add n) x
      rw [show (maps X Y).d 0 f.val = 0 from f.property] at h
      exact sub_eq_zero.mp h.symm }
  natural _ _ _ h g x := f.val.property h (zero_add _) (zero_add _) h g x

theorem natural_closed (f : (all Q).ZMap X Y 0) : closedMap (natural f) = f.val := by
  apply graded_ext
  intro i q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  rfl

namespace Cell
variable (f : Natural X Y)

def out : (maps (coneOf f) X).X 1 :=
  times (add_zero 1) (Up.suspension X).up (closedMap (lastLeg f))

theorem out_at (i : Q.Obj) (q : ℤ) (x : ((coneOf f).c i).X q) :
    (out f).val i q (q+1) ⟨by omega⟩ x = x.2 := by
  rw [out,times_at _ _ _ _ _ (zero_add q),Up.read_up]
  rfl

theorem out_closed : (maps (coneOf f) X).d 1 (out f) = 0 :=
  times_closed _ (Up.suspension X).up_closed (closed_d _)

def front : (maps (coneOf f) Y).X 0 :=
  ⟨fun i q t e => by
    have h := e.down
    obtain ⟨rfl⟩ : q=t := by omega
    exact LinearMap.fst _ _ _,by
      intro i j q r s t m a b c e g x
      obtain ⟨rfl⟩ : q=t := by omega
      obtain ⟨rfl⟩ : s=m := by omega
      rfl⟩

theorem front_at (i : Q.Obj) (q : ℤ) (x : ((coneOf f).c i).X q) :
    (front f).val i q q ⟨zero_add q⟩ x = x.1 := rfl

theorem snd_at (i : Q.Obj) (q : ℤ) (x : (X.c i).X (q+1)) :
    (Cells.snd f).val i (q+1) q ⟨by omega⟩ x = (0,x) := Cells.sndApp_eq _ _ _ _

theorem snd_closed :
    (maps X (coneOf f)).d (-1) (Cells.snd f) =
      times (zero_add 0) (closedMap (Cells.fst f)) (closedMap f) := by
  apply graded_ext
  intro i r t e x
  obtain ⟨rfl⟩ : r=t := by omega
  obtain ⟨q,rfl⟩ : ∃ q : ℤ,r=q+1 := ⟨r-1,by omega⟩
  rw [maps_d _ i (show -1+(q+1)=q by omega),snd_at,snd_at,twist,
    if_neg (by decide : ¬(-1:ℤ)%2=0),sub_neg_eq_add,times_at _ _ _ _ _ (zero_add (q+1))]
  change ((Y.c i).d q 0 + (f.atObj i).app (q+1) x,-(X.c i).d (q+1) x) +
    (0,(X.c i).d (q+1) x) = ((f.atObj i).app (q+1) x,0)
  exact Prod.ext (by dsimp;rw [map_zero,zero_add,add_zero]) (neg_add_cancel _)

def test : (all Q).Test X Y (coneOf f) where
  f := ⟨closedMap f,closed_d _⟩
  i := ⟨closedMap (Cells.fst f),closed_d _⟩
  h := Cells.snd f
  dh := snd_closed f

variable {T : ModuleR Q}

theorem ev_at (x : (maps T Y).X n) (y : (maps T X).X (n+1))
    (i : Q.Obj) {q t : ℤ} (e : n+q=t) (a : (T.c i).X q) :
    ((test f).ev n T (x,y)).val i q t ⟨e⟩ a =
      (x.val i q t ⟨e⟩ a,y.val i q (t+1) ⟨shifted e⟩ a) := by
  change (times (zero_add n) (closedMap (Cells.fst f)) x).val i q t ⟨e⟩ a +
    (times (show -1+(n+1)=n by omega) (Cells.snd f) y).val i q t ⟨e⟩ a = _
  rw [times_at _ _ _ _ _ e,times_at _ _ _ _ _ (shifted e),snd_at]
  change (x.val i q t ⟨e⟩ a,0) + (0,y.val i q (t+1) ⟨shifted e⟩ a) = _
  exact Prod.ext (add_zero _) (zero_add _)

def split (n : ℤ) (z : (maps T (coneOf f)).X n) :=
  (times (zero_add n) (front f) z,times (show 1+n=n+1 by omega) (out f) z)

theorem split_ev (n : ℤ) (z : (maps T Y).X n × (maps T X).X (n+1)) :
    split f n ((test f).ev n T z) = z := by
  obtain ⟨x,y⟩ := z
  apply Prod.ext
  · apply graded_ext
    intro i q t e a
    change (times (zero_add n) (front f) ((test f).ev n T (x,y))).val i q t ⟨e⟩ a = _
    rw [times_at _ _ _ _ _ e,front_at,ev_at]
  · apply graded_ext
    intro i q t e a
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    change (times (show 1+n=n+1 by omega) (out f) ((test f).ev n T (x,y))).val i q (n+q+1) ⟨e⟩ a = _
    rw [times_at _ _ _ _ _ rfl,out_at,ev_at]

theorem ev_split (n : ℤ) (z : (maps T (coneOf f)).X n) :
    (test f).ev n T (split f n z) = z := by
  apply graded_ext
  intro i q t e a
  rw [split,ev_at,times_at _ _ _ _ _ e,times_at _ _ _ _ _ e,front_at,out_at]
  exact Prod.ext rfl rfl

theorem bij (T : ModuleR Q) (n : ℤ) : Function.Bijective (((test f).check T).app n) :=
  ⟨Function.LeftInverse.injective (g:=split f n) (split_ev f n),
   Function.RightInverse.surjective (g:=split f n) (ev_split f n)⟩

#print axioms natural_closed
#print axioms out_closed
#print axioms snd_closed
#print axioms test
#print axioms ev_at
#print axioms bij
end Cell

theorem all_cones (Q : Source.{0,0,0} k) : (all Q).Cones := by
  intro X Y f
  refine ⟨coneOf (natural f),Cell.test (natural f),Subtype.ext (natural_closed f),?_⟩
  intro T
  exact DiagonalTriangle.bij_quasi _ _ (Cell.bij _ T)

theorem pre (Q : Source.{0,0,0} k) : (all Q).Pretriangulated :=
  ⟨all_shifts Q,all_cones Q⟩

#print axioms all_cones
#print axioms pre
end HigherReconstruction.PointRecovery.Morita.DGRight
end
