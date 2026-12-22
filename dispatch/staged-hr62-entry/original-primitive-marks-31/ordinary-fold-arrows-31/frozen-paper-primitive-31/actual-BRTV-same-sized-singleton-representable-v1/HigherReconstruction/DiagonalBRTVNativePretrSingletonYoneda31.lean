import HigherReconstruction.DiagonalSelectedTwRightYoneda

/-! Actual dg Yoneda singleton representables in the universes of
the sized Q₁/Q₂ tables. The Hom and inverse are the original
right-module maps read at the identity, not a one-term replacement
for the pretriangulated hull. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativePretrRight31
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalTriangle
universe u v
variable {k : Type u} [Field k] {S : Type v}
variable (L : Table.{u,v,v} k S)

def source31 : Source.{u,v,v} k where
  Obj := S
  arrows := L.hom
  unit := L.id
  mul _ _ f g := L.m rfl f g

def singleton31 (a : S) : ModuleR (source31 L) where
  c i := L.hom i a
  act {X Y} _ _ _ e := (L.m (a:=X) (b:=Y) (c:=a) e).flip
  unital _ _ x := (L.unit x).2
  assoc _ _ _ x g f := L.assoc rfl rfl x g f
  leibniz _ _ x f := L.leibniz rfl x f

variable (a : S) (M : ModuleR (source31 L))

def singletonSend31 (n : ℤ) : (M.c a).X n →ₗ[k] (maps (singleton31 L a) M).X n where
  toFun x := ⟨fun i q t e => (M.act (X:=i) (Y:=a) n q t e.down).flip x, by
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

theorem singletonSend_at31 (n : ℤ) (x : (M.c a).X n) (i : S)
    {q t : ℤ} (e : n+q=t) (f : (L.hom i a).X q) :
    (singletonSend31 L a M n x).val i q t ⟨e⟩ f = M.act (X:=i) (Y:=a) n q t e f x := rfl

def singletonRow31 : Chain (M.c a) (maps (singleton31 L a) M) where
  app := singletonSend31 L a M
  comm n x := by
    apply graded_ext
    intro i q t e f
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    rw [maps_d _ i rfl,singletonSend_at31,singletonSend_at31,singletonSend_at31,M.leibniz]
    exact add_sub_cancel_right _ _

def singletonRead31 (n : ℤ) : (maps (singleton31 L a) M).X n →ₗ[k] (M.c a).X n where
  toFun F := F.val a 0 n ⟨add_zero n⟩ (L.id a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singletonRead_row31 (n : ℤ) (x : (M.c a).X n) :
    singletonRead31 L a M n ((singletonRow31 L a M).app n x) = x := M.unital a n x

theorem singletonRow_read31 (n : ℤ) (F : (maps (singleton31 L a) M).X n) :
    (singletonRow31 L a M).app n (singletonRead31 L a M n F) = F := by
  apply graded_ext
  intro i q t e f
  have b := F.property (X:=i) (Y:=a) (zero_add q) (add_zero n) e e f (L.id a)
  change F.val i q t ⟨e⟩ (L.m (zero_add q) (L.id a) f) = _ at b
  rw [(L.unit f).1] at b
  exact b.symm

theorem singletonRow_bij31 (n : ℤ) : Function.Bijective ((singletonRow31 L a M).app n) :=
  ⟨Function.LeftInverse.injective (g:=singletonRead31 L a M n) (singletonRead_row31 L a M n),
    Function.RightInverse.surjective (g:=singletonRead31 L a M n) (singletonRow_read31 L a M n)⟩

theorem singletonPreservesOne31 :
    (singletonRow31 L a (singleton31 L a)).app 0 (L.id a) = one (singleton31 L a) := by
  apply graded_ext
  intro i q t e f
  obtain ⟨rfl⟩ : q=t := by omega
  exact (L.unit f).1

theorem singletonPreservesComp31 {a b c : S} {p q n : ℤ} (e : p+q=n)
    (x : (L.hom b c).X p) (y : (L.hom a b).X q) :
    (singletonRow31 L a (singleton31 L c)).app n (L.m e x y) =
      times e ((singletonRow31 L b (singleton31 L c)).app p x)
        ((singletonRow31 L a (singleton31 L b)).app q y) := by
  apply graded_ext
  intro i r t h f
  exact L.assoc e h x y f

#print axioms source31
#print axioms singleton31
#print axioms singletonRow31
#print axioms singletonRead_row31
#print axioms singletonRow_read31
#print axioms singletonRow_bij31
#print axioms singletonPreservesOne31
#print axioms singletonPreservesComp31
end HigherReconstruction.PointRecovery.Morita.NativePretrRight31
end
