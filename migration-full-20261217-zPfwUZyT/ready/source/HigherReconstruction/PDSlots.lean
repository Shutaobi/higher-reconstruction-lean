import HigherReconstruction.PDPairTests
import HigherReconstruction.PDWords

/-!
# Split corner coordinates and the induced ordinary product law

`lift` is the inclusion of the completed corner; `cut` is its
continuous projection. Multiplication in the four possible combinations
is the transpose of the projected test coproduct below.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

structure Slot (A : Discrete k V) where
  U : Cell k
  inc : Arrow U.data A
  proj : Arrow A U.data
  retr : ∀ x, proj.f (inc.f x) = x

namespace Slot

def all (A : Discrete k V) : Slot A :=
  let i : Arrow A A := ⟨LinearMap.id,fun h => h,fun _ => rfl⟩
  ⟨Cell.of A,i,i,fun _ => rfl⟩

def of (P : Idem A) : Slot A :=
  ⟨Cell.of P.range,P.into,P.onto,P.onto_into⟩

variable (S U R L : Slot A)

def lift : S.U.E →ₗ[k] Dual k V := S.proj.pc.f
def cut : Dual k V →ₗ[k] S.U.E := S.inc.pc.f
def project : Module.End k (Dual k V) := S.lift.comp S.cut

theorem cut_lift (l : S.U.E) : S.cut (S.lift l) = l := by
  ext x
  change l (S.proj.f (S.inc.f x)) = l x
  rw [S.retr]

theorem lift_inj : Function.Injective S.lift :=
  Function.LeftInverse.injective (S.cut_lift)

theorem project_lift (l : S.U.E) : S.project (S.lift l) = S.lift l := by
  rw [project,LinearMap.comp_apply,cut_lift]

theorem project_of (P : Idem A) (l : Dual k V) : (of P).project l = P.toArrow.pc.f l := rfl

theorem project_all (l : Dual k V) : (all A).project l = l := rfl

variable (p : Arrow A (A.tensor A))

def split : Arrow S.U.data (U.U.data.tensor R.U.data) :=
  (U.proj.tensor R.proj).comp (p.comp S.inc)

theorem split_prod (x : U.U.E) (y : R.U.E) :
    (S.split U R p).mulTest x y = S.cut (p.mulTest (U.lift x) (R.lift y)) := by
  ext z
  change pairing x y (TensorProduct.map U.proj.f R.proj.f (p.f (S.inc.f z))) = _
  rw [pair_map];rfl

def Stable : Prop := ∀ x y, S.project (p.mulTest (U.lift x) (R.lift y)) =
  p.mulTest (U.lift x) (R.lift y)

theorem stable_mul (h : S.Stable U R p) (x : U.U.E) (y : R.U.E) :
    S.lift ((S.split U R p).mulTest x y) = p.mulTest (U.lift x) (R.lift y) := by
  rw [split_prod];exact h _ _

theorem coassoc (assoc : ∀ x y z, p.mulTest (p.mulTest x y) z = p.mulTest x (p.mulTest y z))
    (hl : U.Stable U L p) (hr : R.Stable L R p) :
    Edge.Coassoc (S.split U R p) (U.split U L p) (R.split L R p) := by
  apply Arrow.coassoc_of_mul
  intro x y z
  rw [S.split_prod,S.split_prod,U.stable_mul U L p hl,R.stable_mul L R p hr,assoc]

variable (F : Arrow A B) (T : Slot B)
def restrict : Arrow S.U.data T.U.data := T.proj.comp (F.comp S.inc)

def Commutes : Prop := ∀ l, S.project (F.pc.f l) = F.pc.f (T.project l)

theorem lift_natural (h : S.Commutes F T) (l : T.U.E) :
    S.lift ((S.restrict F T).pc.f l) = F.pc.f (T.lift l) := by
  change S.project (F.pc.f (T.lift l)) = _
  rw [h,T.project_lift]

theorem split_natural (U' R' : Slot B) (p' : Arrow B (B.tensor B))
    (hm : ∀ l m, p.mulTest (F.pc.f l) (F.pc.f m) = F.pc.f (p'.mulTest l m))
    (hs : S.Commutes F T) (hu : U.Commutes F U') (hr : R.Commutes F R')
    (h : S.Stable U R p) (h' : T.Stable U' R' p') (x : S.U.V) :
    ((U.restrict F U').tensor (R.restrict F R')).f ((S.split U R p).f x) =
      (T.split U' R' p').f ((S.restrict F T).f x) := by
  apply Arrow.preserves_of_mul
  intro l m
  apply S.lift_inj
  rw [S.stable_mul U R p h, U.lift_natural F U' hu,R.lift_natural F R' hr,
    S.lift_natural F T hs,T.stable_mul U' R' p' h',hm]

#print axioms coassoc
#print axioms split_natural
end Slot
end HigherReconstruction.PCDual

