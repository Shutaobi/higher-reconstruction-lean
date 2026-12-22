import HigherReconstruction.DiagonalBRTVNativeSizedRightConeCells31
import HigherReconstruction.DiagonalBRTVNativeSizedRightNaturalOfClosed31
import HigherReconstruction.DiagonalBRTVAdmit

/-! The actual signed right-module cone gives a Yoneda Test for every probe in the genuine native-sized right category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalWeights DiagonalNativeSizedRight31 DiagonalTriangle
universe u
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k}
variable {X Y Z : ModuleR Q} {p q n : ℤ}

namespace Cell
variable (f : Natural X Y)

def out : (maps (coneOf f) X).X 1 :=
  ⟨fun i q t e => by
      have h := e.down
      obtain ⟨rfl⟩ : q+1=t := by omega
      exact LinearMap.snd _ _ _, by
    intro i j q r s t m a b c e g x
    obtain ⟨rfl⟩ : q+1=t := by omega
    obtain ⟨rfl⟩ : s+1=m := by omega
    rfl⟩

theorem out_at (i : Q.Obj) (q : ℤ) (x : ((coneOf f).c i).X q) :
    (out f).val i q (q+1) ⟨by omega⟩ x = x.2 := rfl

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

def test : (sizedRightAllTable31 Q).Test X Y (coneOf f) where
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

#print axioms out_at
#print axioms snd_closed
#print axioms test
#print axioms ev_at
#print axioms bij
end Cell

end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
