import HigherReconstruction.OGArrows

/-!
# A typed zigzag of nonpositive pseudocompact inputs and its ordinary output

No edges of the output are supplied. In particular reversals are not
inverted as ring maps. Each is separately proved a quasi-isomorphism
of genuine ordinary dg algebras and used with its own orientation.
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
  {A : Discrete k V} {B : Discrete k W} {C : Discrete k X}

namespace Ordinary
variable {G : Grading k V} {H : Grading k W}


structure PC (k : Type u) [Field k] where
  space : Cell k
  data : AlgebraData space.data
  unit : data.pointed.UnitAt

namespace PC
variable (S T U : PC k)
def original := (coefficient S.unit).dg
def adjoin := (words S.unit).dg

structure Change (S T : PC k) where
  hom : T.data.Hom S.data
  one : hom.f.f S.unit.one = T.unit.one
  quasi : QuasiIso hom.f

inductive ChainOf : PC k → PC k → Type (u+1) where
  | nil (S : PC k) : ChainOf S S
  | fwd {S T U} : ChainOf S T → Change T U → ChainOf S U
  | bwd {S T U} : ChainOf S T → Change U T → ChainOf S U

namespace Change
variable {S T U} (f : Change S T)
def before : DG.Arrow S.original T.original :=
  Ordinary.Change.source f.hom S.unit T.unit f.one f.quasi
def after : DG.Arrow S.adjoin T.adjoin :=
  Ordinary.Change.induced f.hom S.unit T.unit f.one f.quasi
end Change

namespace ChainOf
variable {S T U}

def before : {S T : PC k} → ChainOf S T → DG.Zigzag S.original T.original
  | _,_,.nil _ => .nil _
  | _,_,.fwd p f => .fwd p.before f.before
  | _,_,.bwd p f => .bwd p.before f.before

def after : {S T : PC k} → ChainOf S T → DG.Zigzag S.adjoin T.adjoin
  | _,_,.nil _ => .nil _
  | _,_,.fwd p f => .fwd p.after f.after
  | _,_,.bwd p f => .bwd p.after f.after

open HigherReconstruction.CompletedQuotient
variable {I J : Type u} {q : GradedQuiver I J} {e : I} (p : ChainOf S T)
    (M : Path.Model q e T.data.pointed)

def deleted : DG.Zigzag S.adjoin (Surviving.deleted M).dg :=
  .fwd p.after (Surviving.projection M T.unit)

def cohomology (n : ℤ) :
    (whole S.adjoin.gr).H n ≃ₗ[k] (whole (Surviving.deleted M).dg.gr).H n :=
  (p.deleted M).equiv n

#print axioms deleted
#print axioms cohomology
end ChainOf
end PC
end Ordinary
end HigherReconstruction.PCDual
