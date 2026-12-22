import HigherReconstruction.PDProduct

/-!
# All adjacent products are induced by the original multiplication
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

namespace Pointed
variable (D : Pointed A)

theorem fixed_l (x : D.l.U.E) : D.mul (D.l.lift x) D.e = D.l.lift x := by
  rw [←D.project_l,D.l.project_lift]

theorem fixed_r (x : D.r.U.E) : D.mul D.e (D.r.lift x) = D.r.lift x := by
  rw [←D.project_r,D.r.project_lift]

theorem stable_dd : (Slot.all A).Stable (Slot.all A) (Slot.all A) D.p := fun _ _ => rfl

theorem stable_dl : D.l.Stable (Slot.all A) D.l D.p := by
  intro x y
  rw [D.project_l]
  change D.mul (D.mul _ _) D.e = D.mul _ _
  rw [D.assoc_mul,D.fixed_l]

theorem stable_rd : D.r.Stable D.r (Slot.all A) D.p := by
  intro x y
  rw [D.project_r]
  change D.mul D.e (D.mul _ _) = D.mul _ _
  rw [←D.assoc_mul,D.fixed_r]

theorem stable_rl : D.m.Stable D.r D.l D.p := by
  intro x y
  rw [D.project_m]
  change D.mul (D.mul D.e (D.mul _ _)) D.e = D.mul _ _
  rw [←D.assoc_mul D.e,D.fixed_r,D.assoc_mul,D.fixed_l]

def products : Pieces.Products D.corners.pieces where
  dd := (Slot.all A).split (Slot.all A) (Slot.all A) D.p
  dl := D.l.split (Slot.all A) D.l D.p
  rd := D.r.split D.r (Slot.all A) D.p
  rl := D.m.split D.r D.l D.p

theorem prod_dd (x y : Dual k V) : D.products.dd.mulTest x y = D.mul x y :=
  (Slot.all A).stable_mul (Slot.all A) (Slot.all A) D.p D.stable_dd x y

theorem prod_dl (x : Dual k V) (y : D.l.U.E) :
    D.l.lift (D.products.dl.mulTest x y) = D.mul x (D.l.lift y) :=
  D.l.stable_mul (Slot.all A) D.l D.p D.stable_dl x y

theorem prod_rd (x : D.r.U.E) (y : Dual k V) :
    D.r.lift (D.products.rd.mulTest x y) = D.mul (D.r.lift x) y :=
  D.r.stable_mul D.r (Slot.all A) D.p D.stable_rd x y

theorem prod_rl (x : D.r.U.E) (y : D.l.U.E) :
    D.m.lift (D.products.rl.mulTest x y) = D.mul (D.r.lift x) (D.l.lift y) :=
  D.m.stable_mul D.r D.l D.p D.stable_rl x y

variable (E : Pointed B) (F : Arrow A B)

theorem preserves_products (h : D.Hom E F) :
    D.products.Preserves E.products (D.corners.map E.corners F) := by
  have hd := comm_d F
  have hl := D.comm_l E F h
  have hm := D.comm_m E F h
  have hr := D.comm_r E F h
  exact ⟨(Slot.all A).split_natural (Slot.all A) (Slot.all A) D.p F (Slot.all B)
      (Slot.all B) (Slot.all B) E.p h.mult hd hd hd D.stable_dd E.stable_dd,
    D.l.split_natural (Slot.all A) D.l D.p F E.l (Slot.all B) E.l E.p h.mult
      hl hd hl D.stable_dl E.stable_dl,
    D.r.split_natural D.r (Slot.all A) D.p F E.r E.r (Slot.all B) E.p h.mult
      hr hr hd D.stable_rd E.stable_rd,
    D.m.split_natural D.r D.l D.p F E.m E.r E.l E.p h.mult
      hm hr hl D.stable_rl E.stable_rl⟩

#print axioms preserves_products
#print axioms prod_rl
end Pointed
end HigherReconstruction.PCDual

