import HigherReconstruction.DiagonalNormalSplit
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

/-- A grading of the algebra, not of its normalized quotient. -/
structure Pieces (k A : Type) [Field k] [Ring A] [Algebra k A] where
  G : ℤ → Submodule k A
  direct : DirectSum.IsInternal G
  unit : (1:A) ∈ G 0
  times : ∀ {p q : ℤ} {a b : A}, a ∈ G p → b ∈ G q → a*b ∈ G (p+q)

namespace Pieces
variable (P : Pieces k A) {p q : ℤ} {x y : A}

def byDegree (f : ℤ → k) : A →ₗ[k] A :=
  (DirectSum.toModule k ℤ A fun m => f m • (P.G m).subtype).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P.G) P.direct).symm.toLinearMap

theorem weighted (f : ℤ → k) (h : x ∈ P.G p) : P.byDegree f x = f p • x := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap P.G) P.direct
  let z : P.G p := ⟨x,h⟩
  let w := DirectSum.lof k ℤ (fun i => P.G i) p z
  have e : s w = x := DirectSum.coeLinearMap_of P.G p z
  change DirectSum.toModule k ℤ A _ (s.symm x) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  rfl

theorem all (C : A → Prop) (x : A) (gen : ∀ p a, a ∈ P.G p → C a)
    (zero : C 0) (add : ∀ a b, C a → C b → C (a+b)) : C x :=
  Submodule.iSup_induction P.G (motive:=C) (show x ∈ ⨆ p, P.G p by
    rw [P.direct.submodule_iSup_eq_top]; exact Submodule.mem_top) gen zero add

def sign : A →ₐ[k] A :=
  let L := P.byDegree (parity k)
  AlgHom.ofLinearMap L
    (by rw [weighted _ _ P.unit]; simp [parity])
    (by
      intro x y
      refine P.all (fun u => L (u*y) = L u * L y) x ?_ ?_ ?_
      · intro p a ha
        refine P.all (fun v => L (a*v) = L a * L v) y ?_ ?_ ?_
        · intro q b hb
          dsimp only [L]
          rw [P.weighted _ (P.times ha hb),P.weighted _ ha,P.weighted _ hb,parity_add,
            smul_mul_assoc,mul_smul_comm,smul_smul]
        · dsimp only; rw [mul_zero,map_zero,mul_zero]
        · intro b c hb hc;rw [mul_add,map_add,hb,hc,map_add,mul_add]
      · dsimp only;rw [zero_mul,map_zero,zero_mul]
      · intro a b ha hb;rw [add_mul,map_add,ha,hb,map_add,add_mul])

theorem sign_at (h : x ∈ P.G p) : P.sign x = parity k p • x := P.weighted _ h

#print axioms weighted
#print axioms sign_at
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
