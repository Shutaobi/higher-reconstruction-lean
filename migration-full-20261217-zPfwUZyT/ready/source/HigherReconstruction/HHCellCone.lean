import HigherReconstruction.HHCellTail

/-!
# Adjoining one free dg generator of degree j

A class a in degree j+1 gives a literal differential on X × Q with
d(0,1) = (a,0). This is the cohomological cone on Q[-j-1] → X. The
shift on Q therefore contributes the sign (-1)^j to its differential.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

structure Cell (V : Target P X) (j : ℤ) where
  x : X
  wt : x ∈ V.weight (j+1)
  closed : V.δ x = 0

def pairAction (V : Target P X) : RightAct k Q (X × Q) where
  act := {
    toFun q := (V.action.act q).prodMap ((LinearMap.mul k Q).flip q)
    map_add' q r := by
      apply LinearMap.ext
      intro z
      simp only [map_add,LinearMap.prodMap_apply,LinearMap.add_apply]
      rfl
    map_smul' c q := by
      apply LinearMap.ext
      intro z
      simp only [map_smul,LinearMap.prodMap_apply,LinearMap.smul_apply,RingHom.id_apply]
      rfl
  }
  one z := Prod.ext (V.action.one z.1) (mul_one z.2)
  mul q r z := Prod.ext (V.action.mul q r z.1) (mul_assoc z.2 q r).symm

namespace Cell
variable {V : Target P X} {j : ℤ} (a : Cell V j)

def cone : Target P (X × Q) where
  action := pairAction V
  δ := ((V.δ.comp (LinearMap.fst k X Q)) +
    ((V.action.act.flip a.x).comp (LinearMap.snd k X Q))).prod
      (koszulSign k j • P.dQ.comp (LinearMap.snd k X Q))
  weight i := (V.weight i).prod (P.weight (i-j))
  square z := by
    change (V.δ (V.δ z.1 + V.action.act z.2 a.x) +
        V.action.act (koszulSign k j • P.dQ z.2) a.x,
        koszulSign k j • P.dQ (koszulSign k j • P.dQ z.2)) = (0,0)
    rw [map_add,V.square,V.leibniz _ a.x a.wt,a.closed,map_zero,← neg_sign,
        map_smul,LinearMap.smul_apply,map_smul,P.dQ_sq,smul_zero,smul_zero]
    simp
  δ_grade i z hz := by
    constructor
    · refine Submodule.add_mem _ (V.δ_grade _ _ hz.1) ?_
      rw [show i+1 = (j+1)+(i-j) by omega]
      exact V.act_weight a.wt hz.2
    · rw [show i+1-j = i-j+1 by omega]
      exact Submodule.smul_mem _ _ (P.dQ_grade hz.2)
  act_grade i z hz b := by
    constructor
    · exact V.act_grade i z.1 hz.1 b
    · rw [show i+(M.g b+1)-j = i-j+(M.g b+1) by omega]
      exact P.mul_grade hz.2 (P.atom_weight b)
  leibniz i z hz q := by
    apply Prod.ext
    · change V.δ (V.action.act q z.1) + V.action.act (z.2*q) a.x =
        V.action.act q (V.δ z.1 + V.action.act z.2 a.x) +
          koszulSign k i • V.action.act (P.dQ q) z.1
      rw [V.leibniz i _ hz.1, V.action.mul, map_add]
      abel
    · change koszulSign k j • P.dQ (z.2*q) =
        (koszulSign k j • P.dQ z.2)*q + koszulSign k i • (z.2*P.dQ q)
      rw [P.dQ_leibniz hz.2,smul_add,smul_mul_assoc,smul_smul,
        ← koszulSign_add,show j+(i-j) = i by omega]

theorem cone_δ (z : X × Q) : a.cone.δ z =
    (V.δ z.1 + V.action.act z.2 a.x,koszulSign k j • P.dQ z.2) := rfl

theorem cone_act (z : X × Q) (q : Q) :
    a.cone.action.act q z = (V.action.act q z.1, z.2*q) := rfl

theorem cone_wt (z : X × Q) (i : ℤ) :
    z ∈ a.cone.weight i ↔ z.1 ∈ V.weight i ∧ z.2 ∈ P.weight (i-j) := Iff.rfl

theorem base_wt {i : ℤ} {x : X} (hx : x ∈ V.weight i) : (x,0) ∈ a.cone.weight i :=
  ⟨hx,Submodule.zero_mem _⟩

theorem base_d (x : X) : a.cone.δ (x,0) = (V.δ x,0) := by
  simp [cone_δ]

theorem base_act (x : X) (q : Q) : a.cone.action.act q (x,0) = (V.action.act q x,0) := by
  simp [cone_act]

theorem gen_wt : ((0,1) : X × Q) ∈ a.cone.weight j := by
  rw [cone_wt,sub_self]
  exact ⟨Submodule.zero_mem _,P.one_weight⟩

theorem gen_d : a.cone.δ (0,1) = (a.x,0) := by
  simp [cone_δ,P.dQ_one,V.action.one]

theorem gen_act (q : Q) : a.cone.action.act q (0,1) = (0,q) := by
  simp [cone_act]

end Cell
end
end HigherReconstruction.HHCells
