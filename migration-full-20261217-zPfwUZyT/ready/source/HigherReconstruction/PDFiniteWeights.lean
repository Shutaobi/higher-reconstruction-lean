import HigherReconstruction.PDHTheorem

/-!
# All completions are degree by degree

An explicit finite product isomorphism, not just a statement about
vanishing cohomology of high weights. The q=0 slot is retained
also in positive degrees (where it is zero).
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

namespace Pieces
variable {P Q : Pieces k}

abbrev Weights (P : Pieces k) (n : ℤ) :=
  ∀ q : Fin ((-n).toNat+1), ↥((P.term q.val).C n)

def read (P : Pieces k) (n : ℤ) : ↥(P.grade n) →ₗ[k] P.Weights n where
  toFun x q := ⟨x.val q.val,x.property q.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_bijective (P : Pieces k) (n : ℤ) : Function.Bijective (P.read n) := by
  constructor
  · intro x y h
    apply Subtype.ext;funext q
    by_cases hq : q < (-n).toNat+1
    · exact congrArg Subtype.val (congrFun h ⟨q,hq⟩)
    · rw [P.stop n q (by omega) (x.property q),P.stop n q (by omega) (y.property q)]
  · intro x
    let lift : P.Total := fun q => if h : q < (-n).toNat+1 then (x ⟨q,h⟩).val else 0
    have hl : lift ∈ P.grade n := by
      intro q
      dsimp only [lift]
      split
      · rename_i h;exact (x ⟨q,h⟩).property
      · exact ((P.term q).C n).zero_mem
    refine ⟨⟨lift,hl⟩,?_⟩
    funext q;apply Subtype.ext
    change lift q.val = _
    simp only [lift,dif_pos q.isLt]

def finite_weights (P : Pieces k) (n : ℤ) : ↥(P.grade n) ≃ₗ[k] P.Weights n :=
  LinearEquiv.ofBijective _ (P.read_bijective n)

theorem read_word (P : Pieces k) (n : ℤ) (x : P.grade n) (q : Fin ((-n).toNat+1)) :
    (P.finite_weights n x q).val = x.val q.val := rfl

theorem vanish_pos (P : Pieces k) (n : ℤ) (hn : 0 < n) (x : P.grade n) : x.val = 0 := by
  funext q
  exact (P.word q).data.pc_nonpos hn (x.property q)

#print axioms finite_weights
#print axioms vanish_pos
end Pieces
end HigherReconstruction.PCDual

