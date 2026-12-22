import HigherReconstruction.UBEndpoint
import HigherReconstruction.UBChange

/-!
# §6.3: arbitrary intermediate gradings, ordinary dg algebra conclusion

The initial zigzag is in coordinates on pseudocompact dg algebras.
There is no assumption of nonpositivity on any intermediate object,
nor is any zigzag in the truncated or h-adjoined categories assumed.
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


namespace Raw
open Ordinary HigherReconstruction.CompletedQuotient

inductive Zigzag : Raw k → Raw k → Type (u+1) where
  | nil (S : Raw k) : Zigzag S S
  | fwd {S T U : Raw k} : Zigzag S T → U.data.Hom T.data → Zigzag S U
  | bwd {S T U : Raw k} : Zigzag S T → T.data.Hom U.data → Zigzag S U

namespace Zigzag
variable {R T : Raw k} {S U : PC k}

def extend (p : Zigzag R T) (first : PC.ChainOf S R.negative) :
    PC.ChainOf S T.negative := by
  induction p with
  | nil => exact first
  | fwd _ h ih => exact .fwd ih h.change
  | bwd _ h ih => exact .bwd ih h.change

def truncated (p : Zigzag (forget S) (forget U)) : PC.ChainOf S U :=
  .fwd (p.extend (.bwd (.nil _) (endmap S))) (endmap U)

variable (p : Zigzag (forget S) (forget U))

def ordinary : DG.Zigzag S.original U.original := p.truncated.before

def adjoin : DG.Zigzag S.adjoin U.adjoin := p.truncated.after

variable {I J : Type u} {q : GradedQuiver I J} {e : I}
    (M : Path.Model q e U.data.pointed)

def deleted : DG.Zigzag S.adjoin (Surviving.deleted M).dg :=
  p.truncated.deleted M

def cohomology (n : ℤ) :
    (whole S.adjoin.gr).H n ≃ₗ[k] (whole (Surviving.deleted M).dg.gr).H n :=
  (p.deleted M).equiv n

#print axioms ordinary
#print axioms adjoin
#print axioms deleted
#print axioms cohomology

end Zigzag
end Raw
end Unbounded
end HigherReconstruction.PCDual
