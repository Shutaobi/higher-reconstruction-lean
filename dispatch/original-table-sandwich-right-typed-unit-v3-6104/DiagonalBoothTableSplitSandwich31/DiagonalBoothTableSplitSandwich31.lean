import HigherReconstruction.DiagonalEnhancementHom

/-! A literal sandwich in a dg table: its differential and both supported
products, before taking classes. Arithmetic proof arguments are separated
from the actual split maps and the actual degree −1 primitive. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table

open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
  {A B : S} (p : L.ZMap A B 0) (i : L.ZMap B A 0)
  (h : (L.hom B B).X (-1))

def boothSplitSandwich31 : (L.hom A A).X (-1) :=
  L.m (zero_add (-1)) i.val (L.m (add_zero (-1)) h p.val)

def boothSplitIdem31 : (L.hom A A).X 0 :=
  L.m (rfl : (0:ℤ)+0=0) i.val p.val

theorem boothSplitSandwich_d31
    (hx : (L.hom B B).d (-1) h = (show (L.hom B B).X ((-1:ℤ)+1) from L.id B)) :
    (L.hom A A).d (-1) (boothSplitSandwich31 L p i h) = boothSplitIdem31 L p i := by
  let z := L.m (add_zero (-1)) h p.val
  have hp : (L.hom A B).d 0 p.val = 0 := p.property
  have hi : (L.hom B A).d 0 i.val = 0 := i.property
  have hz : (L.hom A B).d (-1) z = p.val := by
    have q := L.leibniz (add_zero (-1)) h p.val
    have tz : twist (-1) (0 : (L.hom A B).X 0) = 0 := by simp [twist]
    rw [hp,hx,map_zero,tz,add_zero] at q
    exact q.trans (L.unit p.val).1
  have q := L.leibniz (zero_add (-1)) i.val z
  rw [hi,map_zero,LinearMap.zero_apply,zero_add,hz] at q
  simpa [boothSplitSandwich31,boothSplitIdem31,z,twist] using q

variable (s : L.m (rfl : (0:ℤ)+0=0) p.val i.val = L.id B)

include s in
theorem boothSplitSandwich_left31 :
    L.m (zero_add (-1)) (boothSplitIdem31 L p i) (boothSplitSandwich31 L p i h) =
      boothSplitSandwich31 L p i h := by
  let z := L.m (add_zero (-1)) h p.val
  change L.m (zero_add (-1)) (L.m rfl i.val p.val) (L.m (zero_add (-1)) i.val z) =
    L.m (zero_add (-1)) i.val z
  calc
    _ = L.m (zero_add (-1)) i.val (L.m (zero_add (-1)) p.val (L.m (zero_add (-1)) i.val z)) :=
      L.reassoc rfl (zero_add (-1)) (zero_add (-1)) (zero_add (-1)) i.val p.val _
    _ = L.m (zero_add (-1)) i.val (L.m (zero_add (-1)) (L.m rfl p.val i.val) z) :=
      congrArg (L.m (zero_add (-1)) i.val)
        (L.reassoc rfl (zero_add (-1)) (zero_add (-1)) (zero_add (-1)) p.val i.val z).symm
    _ = _ := by rw [s,(L.unit z).1]

include s in
theorem boothSplitSandwich_right31 :
    L.m (add_zero (-1)) (boothSplitSandwich31 L p i h) (boothSplitIdem31 L p i) =
      boothSplitSandwich31 L p i h := by
  let z := L.m (add_zero (-1)) h p.val
  let e := L.m (rfl : (0:ℤ)+0=0) i.val p.val
  change L.m (add_zero (-1)) (L.m (zero_add (-1)) i.val z) e =
    L.m (zero_add (-1)) i.val z
  calc
    _ = L.m (zero_add (-1)) i.val (L.m (add_zero (-1)) z e) :=
      L.reassoc (zero_add (-1)) (add_zero (-1)) (add_zero (-1)) (zero_add (-1)) i.val z e
    _ = L.m (zero_add (-1)) i.val (L.m (add_zero (-1)) h (L.m rfl p.val e)) :=
      congrArg (L.m (zero_add (-1)) i.val)
        (L.reassoc (add_zero (-1)) (add_zero (-1)) rfl (add_zero (-1)) h p.val e)
    _ = L.m (zero_add (-1)) i.val (L.m (add_zero (-1)) h (L.m rfl (L.m rfl p.val i.val) p.val)) :=
      congrArg (fun a => L.m (zero_add (-1)) i.val (L.m (add_zero (-1)) h a))
        (L.reassoc rfl rfl rfl rfl p.val i.val p.val).symm
    _ = _ := by
      rw [s]
      exact congrArg (fun a : (L.hom A B).X 0 =>
        L.m (zero_add (-1)) i.val (L.m (add_zero (-1)) h a)) (L.unit p.val).1

#print axioms boothSplitSandwich_d31
#print axioms boothSplitSandwich_left31
#print axioms boothSplitSandwich_right31
end HigherReconstruction.PointRecovery.Morita.Table
