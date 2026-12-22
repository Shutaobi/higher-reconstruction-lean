import HigherReconstruction.GJCoho

/-!
# The algebra isomorphism induced by each ordinary dg zigzag
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

open Ordinary

namespace Coh
variable {S T : DG k}

theorem on_mul (f : DG.Map S T) (x y : H S) :
    (wholeMap f.chain).onH 0 ((algebra S).mul x y) =
      (algebra T).mul ((wholeMap f.chain).onH 0 x) ((wholeMap f.chain).onH 0 y) := by
  obtain ⟨x,rfl⟩ := (B S).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (B S).mkQ_surjective y
  apply congrArg (classOf T)
  apply Subtype.ext
  exact map_mul f.alg x.val y.val

def arrow (F : DG.Arrow S T) :
    (algebra S).carrier.T ≃ₐ[k] (algebra T).carrier.T :=
  (algebra S).equiv (algebra T) (F.equiv 0) (on_mul F.toMap)

def along : {S T : DG k} → DG.Zigzag S T →
    (algebra S).carrier.T ≃ₐ[k] (algebra T).carrier.T
  | _,_,.nil _ => AlgEquiv.refl
  | _,_,.fwd p f => (along p).trans (arrow f)
  | _,_,.bwd p f => (along p).trans (arrow f).symm

theorem along_to_linear (p : DG.Zigzag S T) :
    ∀ x : H S, (along p) x = p.equiv 0 x := by
  induction p with
  | nil => intro x;rw [along,DG.Zigzag.equiv];rfl
  | fwd p f ih =>
    intro x
    rw [along,DG.Zigzag.equiv]
    exact congrArg (f.equiv 0) (ih x)
  | bwd p f ih =>
    intro x
    rw [along,DG.Zigzag.equiv]
    exact congrArg (f.equiv 0).symm (ih x)

#print axioms on_mul
#print axioms along
#print axioms along_to_linear
end Coh
end HigherReconstruction.PCDual.GZ.Jacobi
