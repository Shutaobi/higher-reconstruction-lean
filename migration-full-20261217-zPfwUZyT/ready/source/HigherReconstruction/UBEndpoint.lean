import HigherReconstruction.UBAlgebra
import HigherReconstruction.UBQuasi

/-!
# Endpoints of a zigzag are recovered without a replacement hypothesis

A strictly nonpositive dg algebra is mapped into the category of possibly
unbounded algebras. Its canonical comparison map from the good truncation
is continuous, unital and multiplicative, respects the idempotent, and is
a quasi-isomorphism.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Unbounded


structure Raw (k : Type u) [Field k] where
  V : Type u
  [addV : AddCommGroup V]
  [modV : Module k V]
  space : Space k V
  data : Data space

attribute [instance] Raw.addV Raw.modV

namespace Raw
def negative (R : Raw k) := R.data.pc

variable (A : Discrete k V)

def fromDiscrete : Space k V :=
  ⟨A.C,A.proj,A.image,A.onPiece,A.cover,A.d,A.sq,A.shift⟩

theorem sign_eq : (fromDiscrete A).sign = A.sign := by
  apply LinearMap.ext
  apply A.generate
  · rw [map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro n x hx
    rcases le_or_gt n 0 with hn|hn
    · have he : (fromDiscrete A).sign x = Space.parity k n • x :=
        (fromDiscrete A).sign_on (n:=n) hx
      rw [he,A.sign_on hx,Space.parity,Discrete.parity,show n.natAbs=(-n).toNat from by omega]
    · rw [A.nonpos hn hx,map_zero,map_zero]

def rawCoproduct (R : AlgebraData A) : Coproduct (fromDiscrete A) where
  p := R.pointed.p.f
  graded := R.pointed.p.graded
  comm := by
    intro x
    rw [Space.tensorD,sign_eq]
    exact R.pointed.p.comm x

variable (S : Ordinary.PC k)

def raw : Data (fromDiscrete S.space.data) where
  m := rawCoproduct _ S.data
  assoc := S.data.pointed.assoc
  e := S.data.e
  grade := S.data.grade
  closed := S.data.closed
  idem := S.data.pointed.idem
  one := S.unit.one
  one_grade := S.unit.grade
  one_closed := S.unit.closed
  left := S.unit.left
  right := S.unit.right

def forget : Raw k where
  V := S.space.V
  space := fromDiscrete S.space.data
  data := raw S

def inclusion : S.data.Hom (raw S).truncated where
  f := (fromDiscrete S.space.data).incl
  cont := (fromDiscrete S.space.data).continuous
  vertex := (raw S).vertex
  mult := by
    intro x y
    rw [← S.data.mul_eq]
    exact (raw S).incl_mult x y

def endmap : Ordinary.PC.Change (forget S).negative S where
  hom := inclusion S
  one := (raw S).unital
  quasi := (fromDiscrete S.space.data).inclusion_good
    (fun _ hn _ hx => S.space.data.pc_nonpos hn hx)

#print axioms sign_eq
#print axioms inclusion
#print axioms endmap

end Raw
end Unbounded
end HigherReconstruction.PCDual
