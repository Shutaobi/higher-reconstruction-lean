import HigherReconstruction.DiagonalEnhancementRoute
import HigherReconstruction.DiagonalEnrichedLeibniz
/-! Actual dg Yoneda for the small category on the selected labels.
A graded right-module map is determined, even before passing to
cycles or cohomology, by the value at the unit of the representing
object. The target has Type 1 objects and Type 0 morphism spaces. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k O : Type} [Field k] {Q : Source.{0,0,0} k}
    {X Y Z : ModuleR Q} {p q n : ℤ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7600


def comp (e : p+q=n) :
    (maps Y Z).X p →ₗ[k] (maps X Y).X q →ₗ[k] (maps X Z).X n where
  toFun f := {
    toFun := times e f
    map_add' := times_add e f
    map_smul' c g := by
      apply graded_ext
      intro T r b h x
      exact map_smul (f.val T (q+r) b ⟨by omega⟩) c _ }
  map_add' _ _ := by apply LinearMap.ext; intro; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro; rfl

/-- The dg category of all right modules, with no derived
localization. Ordinary Hom here is the full enriched Hom. -/
def all (Q : Source.{0,0,0} k) : Table.{0,0,1} k (ModuleR Q) where
  hom := maps
  id := one
  m := comp
  closed X := closed_d (Natural.id X)
  unit x := ⟨one_times x,times_one x⟩
  assoc e h f g t := times_assoc e h rfl (by omega) f g t
  leibniz e f g := times_d e f g

def category (Q : Source.{0,0,0} k) : Category.{0,0,1} k := ⟨ModuleR Q,all Q⟩

variable (L : Table.{0,0,0} k O)

def src : Source.{0,0,0} k where
  Obj := O
  arrows := L.hom
  unit := L.id
  mul _ _ f g := L.m rfl f g

def hom (a : O) : ModuleR (src L) where
  c i := L.hom i a
  act {X Y} _ _ _ e := (L.m (a:=X) (b:=Y) (c:=a) e).flip
  unital _ _ x := (L.unit x).2
  assoc _ _ _ x g f := L.assoc rfl rfl x g f
  leibniz _ _ x f := L.leibniz rfl x f

variable (a : O) (M : ModuleR (src L))

/-- All homogeneous components, with the right-action convention. -/
def send (n : ℤ) : (M.c a).X n →ₗ[k] (maps (hom L a) M).X n where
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

theorem send_at (n : ℤ) (x : (M.c a).X n) (i : O)
    {q t : ℤ} (e : n+q=t) (f : (L.hom i a).X q) :
    (send L a M n x).val i q t ⟨e⟩ f = M.act (X:=i) (Y:=a) n q t e f x := rfl

def row : Chain (M.c a) (maps (hom L a) M) where
  app := send L a M
  comm n x := by
    apply graded_ext
    intro i q t e f
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    rw [maps_d _ i rfl,send_at,send_at,send_at,M.leibniz]
    exact add_sub_cancel_right _ _

def read (n : ℤ) : (maps (hom L a) M).X n →ₗ[k] (M.c a).X n where
  toFun F := F.val a 0 n ⟨add_zero n⟩ (L.id a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem at_unit (n : ℤ) (x : (M.c a).X n) :
    read L a M n ((row L a M).app n x) = x := M.unital a n x

theorem at_arrow (n : ℤ) (F : (maps (hom L a) M).X n) :
    (row L a M).app n (read L a M n F) = F := by
  apply graded_ext
  intro i q t e f
  have b := F.property (X:=i) (Y:=a) (zero_add q) (add_zero n) e e f (L.id a)
  change F.val i q t ⟨e⟩ (L.m (zero_add q) (L.id a) f) = _ at b
  rw [(L.unit f).1] at b
  exact b.symm

theorem row_bij (n : ℤ) : Function.Bijective ((row L a M).app n) :=
  ⟨Function.LeftInverse.injective (g:=read L a M n) (at_unit L a M n),
    Function.RightInverse.surjective (g:=read L a M n) (at_arrow L a M n)⟩

theorem preserves_one :
    (row L a (hom L a)).app 0 (L.id a) = one (hom L a) := by
  apply graded_ext
  intro i q t e f
  obtain ⟨rfl⟩ : q=t := by omega
  exact (L.unit f).1

theorem preserves_comp {a b c : O} (e : p+q=n)
    (x : (L.hom b c).X p) (y : (L.hom a b).X q) :
    (row L a (hom L c)).app n (L.m e x y) =
      times e ((row L b (hom L c)).app p x) ((row L a (hom L b)).app q y) := by
  apply graded_ext
  intro i r t h f
  exact L.assoc e h x y f

def yoneda : L.Embedding (category (src L)).dg where
  obj := hom L
  arrow := {
    f i j := row L i (hom L j)
    one i := preserves_one L i
    mul e x y := preserves_comp L e x y
    quasi i j := DiagonalTriangle.bij_quasi _ _ (row_bij L i (hom L j)) }

theorem fully_faithful (i j : O) (n : ℤ) :
    Function.Bijective (((yoneda L).arrow.f i j).app n) := row_bij L i (hom L j) n

#print axioms all
#print axioms hom
#print axioms row
#print axioms at_unit
#print axioms at_arrow
#print axioms row_bij
#print axioms preserves_one
#print axioms preserves_comp
#print axioms yoneda
#print axioms fully_faithful
end HigherReconstruction.PointRecovery.Morita.DGRight
end
