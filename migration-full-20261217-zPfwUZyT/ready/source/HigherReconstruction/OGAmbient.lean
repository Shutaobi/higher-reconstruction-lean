import HigherReconstruction.OGCarrier

/-!
# Ordinary nonpositive unital differential graded k-algebras

An ambient product of all degrees need not be an internal direct sum.
The carrier of the ring constructed here is only the finite-degree
span. No restriction on dimensions within one degree is imposed.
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


structure Ambient (G : Grading k V) where
  direct : DirectSum.IsInternal (part G)
  negative : ∀ {i x}, 0 < i → x∈G.C i → x=0
  unit : V
  one_mem : unit∈G.C 0
  mul : V →ₗ[k] V →ₗ[k] V
  left : ∀ x, mul unit x = x
  right : ∀ x, mul x unit = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  weight : ∀ {i j x y}, x∈G.C i → y∈G.C j → mul x y ∈ G.C (i+j)
  deriv : ∀ {i x}, x∈G.C i → ∀ y,
    G.d (mul x y) = mul (G.d x) y + Discrete.parity k i • mul x (G.d y)

structure DG (k : Type u) [Field k] where
  T : Type u
  [ring : Ring T]
  [alg : Algebra k T]
  gr : Grading k T
  direct : DirectSum.IsInternal gr.C
  negative : ∀ {i x}, 0 < i → x∈gr.C i → x=0
  one_mem : (1:T) ∈ gr.C 0
  weight : ∀ {i j x y}, x∈gr.C i → y∈gr.C j → x*y ∈ gr.C (i+j)
  deriv : ∀ {i x}, x∈gr.C i → ∀ y,
    gr.d (x*y) = gr.d x * y + Discrete.parity k i • (x * gr.d y)

attribute [instance] DG.ring DG.alg

namespace Ambient
variable (R : Ambient G)

theorem mul_mem {x y : V} (hx : x∈span G) (hy : y∈span G) : R.mul x y ∈ span G := by
  have hl {i : ℤ} {x : V} (he : x∈G.C i) : span G ≤ (span G).comap (R.mul x) :=
    iSup_le fun j _ hf => contains G (i+j) (R.weight he hf)
  have hr : span G ≤ (span G).comap (R.mul.flip y) :=
    iSup_le fun _ _ he => hl he hy
  exact hr hx

def one : span G := ⟨R.unit,contains G 0 R.one_mem⟩
def prod (x y : span G) : span G := ⟨R.mul x.val y.val,R.mul_mem x.property y.property⟩

def ring : Ring (span G) where
  toAddCommGroup := inferInstance
  one := R.one
  mul := R.prod
  mul_assoc x y z := Subtype.ext (R.assoc x.val y.val z.val)
  one_mul x := Subtype.ext (R.left x.val)
  mul_one x := Subtype.ext (R.right x.val)
  zero_mul x := Subtype.ext (map_zero (R.mul.flip x.val))
  mul_zero x := Subtype.ext (map_zero (R.mul x.val))
  left_distrib x y z := Subtype.ext (map_add (R.mul x.val) y.val z.val)
  right_distrib x y z := Subtype.ext (map_add (R.mul.flip z.val) x.val y.val)

def alg : letI := R.ring; Algebra k (span G) := by
  letI := R.ring
  exact Algebra.ofModule
    (fun c x y => Subtype.ext (map_smul (R.mul.flip y.val) c x.val))
    (fun c x y => Subtype.ext (map_smul (R.mul x.val) c y.val))

def dg : DG k where
  T := span G
  ring := R.ring
  alg := R.alg
  gr := finite G
  direct := R.direct
  negative := by
    intro i x hi hx
    exact Subtype.ext (R.negative hi (show x.val∈G.C i from hx))
  one_mem := R.one_mem
  weight := by
    intro i j x y hx hy
    exact R.weight (show x.val∈G.C i from hx) (show y.val∈G.C j from hy)
  deriv := by
    intro i x hx y
    exact Subtype.ext (R.deriv (show x.val∈G.C i from hx) y.val)

#print axioms mul_mem
#print axioms dg
end Ambient
end Ordinary
end HigherReconstruction.PCDual
