import HigherReconstruction.DiagonalBRTVNativeSizedRightHom31
import HigherReconstruction.DiagonalBRTVNativeSingletonRightRep31

/-! Genuine graded right Yoneda on the same actual object and Hom universe.
The inverse is evaluation at the original degree-zero identity;
both maps operate on all homogeneous components. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalNativeSizedRight31
universe u v
variable {k : Type u} [Field k] {O : Type v}
variable (L : Table.{u,v,v} k O)

variable (a : O) (M : ModuleR (singletonRightSource31 L))

/-- All homogeneous components, with the right-action convention. -/
def sizedRightSend31 (n : ℤ) : (M.c a).X n →ₗ[k] (maps (singletonRightRep31 L a) M).X n where
  toFun x := ⟨fun i q t e => (M.act (X := i) (Y := a) n q t e.down).flip x,by
    intro i j q r s t w h e u v g f
    subst s
    exact (act_assoc (X:=i) (Y:=j) (Z:=a) M e v u x f g).symm⟩
  map_add' x y := by
    apply graded_ext
    intro i q t e f
    exact map_add (M.act (X:=i) (Y:=a) n q t e f) x y
  map_smul' c x := by
    apply graded_ext
    intro i q t e f
    exact map_smul (M.act (X:=i) (Y:=a) n q t e f) c x

theorem sizedRightSend_at31 (n : ℤ) (x : (M.c a).X n) (i : O)
    {q t : ℤ} (e : n+q=t) (f : (L.hom i a).X q) :
    (sizedRightSend31 L a M n x).val i q t ⟨e⟩ f = M.act (X:=i) (Y:=a) n q t e f x := rfl

def sizedRightRow31 : Chain (M.c a) (maps (singletonRightRep31 L a) M) where
  app := sizedRightSend31 L a M
  comm n x := by
    apply graded_ext
    intro i q t e f
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    rw [maps_d _ i rfl,sizedRightSend_at31,sizedRightSend_at31,sizedRightSend_at31,M.leibniz]
    exact add_sub_cancel_right _ _

def sizedRightRead31 (n : ℤ) : (maps (singletonRightRep31 L a) M).X n →ₗ[k] (M.c a).X n where
  toFun F := F.val a 0 n ⟨add_zero n⟩ (L.id a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sizedRight_atUnit31 (n : ℤ) (x : (M.c a).X n) :
    sizedRightRead31 L a M n ((sizedRightRow31 L a M).app n x) = x := M.unital a n x

theorem sizedRight_atArrow31 (n : ℤ) (F : (maps (singletonRightRep31 L a) M).X n) :
    (sizedRightRow31 L a M).app n (sizedRightRead31 L a M n F) = F := by
  apply graded_ext
  intro i q t e f
  have b := F.property (X:=i) (Y:=a) (zero_add q) (add_zero n) e e f (L.id a)
  change F.val i q t ⟨e⟩ (L.m (zero_add q) (L.id a) f) = _ at b
  rw [(L.unit f).1] at b
  exact b.symm

theorem sizedRightRow_bij31 (n : ℤ) : Function.Bijective ((sizedRightRow31 L a M).app n) :=
  ⟨Function.LeftInverse.injective (g:=sizedRightRead31 L a M n) (sizedRight_atUnit31 L a M n),
    Function.RightInverse.surjective (g:=sizedRightRead31 L a M n) (sizedRight_atArrow31 L a M n)⟩

#print axioms sizedRightSend31
#print axioms sizedRightSend_at31
#print axioms sizedRightRow31
#print axioms sizedRightRead31
#print axioms sizedRight_atUnit31
#print axioms sizedRight_atArrow31
#print axioms sizedRightRow_bij31
end HigherReconstruction.PointRecovery.Morita.Table
end
