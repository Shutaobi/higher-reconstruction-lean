import HigherReconstruction.DGWindow

/-!
# Koszul sign and the internal differential on all completed words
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


namespace Arrow

theorem mul_sign (p : Arrow A (B.tensor C)) (x : Dual k W) (y : Dual k X) :
    transpose A.sign (p.mulTest x y) =
      p.mulTest (transpose B.sign x) (transpose C.sign y) := by
  have h : transpose (B.tensor C).sign (pairing x y) =
      pairing (transpose B.sign x) (transpose C.sign y) := by
    apply TensorProduct.ext';intro u v
    rw [transpose_apply,Discrete.tensor_sign,pairing_apply,pairing_apply,
      transpose_apply,transpose_apply]
  apply LinearMap.ext;intro a
  rw [transpose_apply,mulTest_apply,p.sign_comm,mulTest_apply,←h,transpose_apply]

end Arrow

namespace Pieces
open Products FiniteInput
variable (P : Pieces k)

def sign : Module.End k P.Total :=
  LinearMap.pi (fun i => (transpose (P.word i).data.sign).comp (LinearMap.proj i))

def internal : Module.End k P.Total :=
  LinearMap.pi (fun i => (P.term i).d.comp (LinearMap.proj i))

theorem sign_at (x : P.Total) (i : ℕ) :
    P.sign x i = transpose (P.word i).data.sign (x i) := rfl

theorem internal_at (x : P.Total) (i : ℕ) :
    P.internal x i = (P.term i).d (x i) := rfl

theorem sign_grade {x : P.Total} {n : ℤ} (hx : x ∈ P.grade n) :
    P.sign x = Discrete.parity k n • x := by
  funext i;exact pc_sign (hx i)

theorem sign_local : FiniteInput P.sign where
  additive := map_add _
  bound := fun n => ⟨n,fun x y h i hi => by rw [sign_at,sign_at,h i hi]⟩

theorem internal_local : FiniteInput P.internal where
  additive := map_add _
  bound := fun n => ⟨n,fun x y h i hi => by rw [internal_at,internal_at,h i hi]⟩

theorem sign_put (i : ℕ) (x : P.At i) :
    P.sign (put i x) = put i (transpose (P.word i).data.sign x) := by
  funext j;rw [sign_at]
  by_cases h : i=j
  · subst j;rw [put_apply,put_apply]
  · rw [put_other i j h,put_other i j h,map_zero]

theorem internal_put (i : ℕ) (x : P.At i) :
    P.internal (put i x) = put i ((P.term i).d x) := by
  funext j;rw [internal_at]
  by_cases h : i=j
  · subst j;rw [put_apply,put_apply]
  · rw [put_other i j h,put_other i j h,map_zero]

namespace Products
variable {P} (p : Products P)

theorem sign_prod (x y : P.Total) : P.sign (p.prod x y) = p.prod (P.sign x) (P.sign y) := by
  refine ((prodL p y).comp P.sign_local).spread (P.sign_local.comp (prodL p (P.sign y))) ?_ x
  intro i u
  refine ((prodR p (put i u)).comp P.sign_local).spread
    (P.sign_local.comp (prodR p (P.sign (put i u)))) ?_ y
  intro j v
  dsimp only
  rw [p.prod_single,P.sign_put,P.sign_put,P.sign_put,p.prod_single]
  exact congrArg (put (P:=P) (i+j)) ((p.split i j).mul_sign u v)

theorem internal_prod (x y : P.Total) :
    P.internal (p.prod x y) = p.prod (P.internal x) y + p.prod (P.sign x) (P.internal y) := by
  refine ((prodL p y).comp P.internal_local).spread
    ((P.internal_local.comp (prodL p y)).sum
      (P.sign_local.comp (prodL p (P.internal y)))) ?_ x
  intro i u
  refine ((prodR p (put i u)).comp P.internal_local).spread
    ((prodR p (P.internal (put i u))).sum
      (P.internal_local.comp (prodR p (P.sign (put i u))))) ?_ y
  intro j v
  dsimp only
  rw [p.prod_single,P.internal_put,P.internal_put,P.sign_put,P.internal_put,
    p.prod_single,p.prod_single,←map_add]
  exact congrArg (put (P:=P) (i+j)) ((p.split i j).mul_diff u v)

#print axioms sign_prod
#print axioms internal_prod
end Products
end Pieces
end HigherReconstruction.PCDual
