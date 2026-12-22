import HigherReconstruction.PDCanonicalTensor
import HigherReconstruction.PDCoassoc

/-!
# Algebraic tests separate tensors and detect corner coassociativity

It suffices to test equalities of ordinary tensors on arbitrary pairs
or triples of dual vectors; no bounded-rank hypothesis on dual tensors.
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


theorem pair_ext {x y : V ⊗[k] W} (h : ∀ (l : Dual k V) (m : Dual k W),
    pairing l m x = pairing l m y) : x = y := by
  let b := Module.Free.chooseBasis k V
  let c := Module.Free.chooseBasis k W
  apply (b.tensorProduct c).ext_elem_iff.mpr
  rintro ⟨i,j⟩
  have e (z : V ⊗[k] W) : (b.tensorProduct c).repr z (i,j) =
      pairing (b.coord i) (c.coord j) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul u v =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply,pairing_apply,
        Module.Basis.coord_apply,Module.Basis.coord_apply,smul_eq_mul,mul_comm]
  rw [e,e,h]

theorem triple_ext {x y : (V ⊗[k] W) ⊗[k] Z}
    (h : ∀ (l : Dual k V) (m : Dual k W) (n : Dual k Z),
      pairing (pairing l m) n x = pairing (pairing l m) n y) : x = y := by
  apply pair_ext;intro t n
  let slice : (V ⊗[k] W) ⊗[k] Z →ₗ[k] V ⊗[k] W :=
    (TensorProduct.rid k _).toLinearMap.comp (TensorProduct.map LinearMap.id n)
  have he (z : (V ⊗[k] W) ⊗[k] Z) (f : Dual k (V ⊗[k] W)) :
      pairing f n z = f (slice z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul u v =>
      unfold slice
      rw [pairing_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
        LinearMap.id_apply,LinearEquiv.coe_coe,TensorProduct.rid_tmul,map_smul,
        smul_eq_mul,mul_comm]
  rw [he,he]
  apply congrArg t
  apply pair_ext;intro l m
  rw [← he,← he,h]

theorem pair_map (s : V →ₗ[k] X) (t : W →ₗ[k] Y) (z : V ⊗[k] W)
    (l : Dual k X) (m : Dual k Y) :
    pairing l m (TensorProduct.map s t z) = pairing (transpose s l) (transpose t m) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u v => rw [TensorProduct.map_tmul,pairing_apply,pairing_apply];rfl

theorem pair_nest (l : Dual k V) (m : Dual k W) (n : Dual k Z)
    (x : V) (u : W ⊗[k] Z) :
    pairing (pairing l m) n (nest x u) = l x * pairing m n u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | tmul y z => rw [nest_pure,pairing_apply,pairing_apply,pairing_apply,mul_assoc]

namespace Arrow

def mulTest (p : Arrow A (B.tensor C)) (l : Dual k W) (m : Dual k Z) :=
  p.pc.f (pairing l m)

theorem mulTest_apply (p : Arrow A (B.tensor C)) (l : Dual k W) (m : Dual k Z)
    (x : V) : p.mulTest l m x = pairing l m (p.f x) := rfl

theorem left_pair (p : Arrow A (A.tensor B)) (l : Dual k V) (m : Dual k W)
    (n : Dual k Z) (u : V ⊗[k] Z) :
    pairing (pairing l m) n (Edge.leftStep p C u) = pairing (p.mulTest l m) n u := by
  rw [Edge.leftStep,pair_map];rfl

theorem right_pair (r : Arrow C (B.tensor C)) (l : Dual k V) (m : Dual k W)
    (n : Dual k Z) (u : V ⊗[k] Z) :
    pairing (pairing l m) n (Edge.rightStep A r u) = pairing l (r.mulTest m n) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x z =>
    have hr : Edge.rightStep A r (x⊗ₜ[k]z) = nest x (r.f z) := by
      rw [Edge.rightStep,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply];rfl
    rw [hr,pair_nest,pairing_apply,mulTest_apply]

theorem coassoc_of_mul {d : Arrow D (A.tensor C)} {p : Arrow A (A.tensor B)}
    {r : Arrow C (B.tensor C)}
    (h : ∀ l m n, d.mulTest (p.mulTest l m) n = d.mulTest l (r.mulTest m n)) :
    Edge.Coassoc d p r := by
  intro x;apply triple_ext;intro l m n
  rw [left_pair,right_pair]
  exact LinearMap.congr_fun (h l m n) x

theorem preserves_of_mul
    {d : Arrow A (B.tensor C)} {d' : Arrow D (E.tensor L)}
    {s : Arrow A D} {t : Arrow B E} {v : Arrow C L}
    (h : ∀ l m, d.mulTest (t.pc.f l) (v.pc.f m) = s.pc.f (d'.mulTest l m)) (x : V) :
    (t.tensor v).f (d.f x) = d'.f (s.f x) := by
  apply pair_ext;intro l m
  change pairing l m (TensorProduct.map t.f v.f (d.f x)) = _
  rw [pair_map]
  exact LinearMap.congr_fun (h l m) x

#print axioms coassoc_of_mul
#print axioms preserves_of_mul
end Arrow
end HigherReconstruction.PCDual

