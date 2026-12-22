import HigherReconstruction.DiagonalLaurentWeights

/-!
# Finite freeness on the actual homogeneous submodules, not a rank assumption

The inverse to coefficient extraction inserts the requisite power of u
in every allowed matrix position and zero in all other positions.
-/

namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian
variable {A B M : Type*} [CommRing A] [AddCommGroup M]
    [Module (Periodic A) M] [Module A M] [IsScalarTower A (Periodic A) M]
    (b : Module.Basis B (Periodic A) M) (w : B → ℤ) (n : ℤ)

def piece : Submodule A (Module.End (Periodic A) M) where
  carrier := {f | degree b w n f}
  zero_mem' := degree.zero _ _ _
  add_mem' := fun hx hy => degree.add hx hy
  smul_mem' := by
    intro c f hf
    have h := degree.scalar (Mono.base c) (show degree b w n f from hf)
    rw [zero_add, IsScalarTower.algebraMap_smul] at h
    exact h

def numerator (w : B → ℤ) (n : ℤ) (ij : B × B) : ℤ := n + w ij.1 - w ij.2

abbrev Slot (w : B → ℤ) (n : ℤ) := {ij : B × B // 2 * (numerator w n ij / 2) = numerator w n ij}

def extract : piece b w n →ₗ[A] (Slot w n → A) where
  toFun f ij := (b.repr (f.val (b ij.val.2)) ij.val.1) (numerator w n ij.val / 2)
  map_add' x y := by
    funext ij
    simp only [Submodule.coe_add, LinearMap.add_apply, map_add, Finsupp.add_apply]
    rfl
  map_smul' a x := by
    funext ij
    simp only [Submodule.coe_smul_of_tower, LinearMap.smul_apply, RingHom.id_apply, Pi.smul_apply]
    rw [← IsScalarTower.algebraMap_smul (Periodic A) a, map_smul, Finsupp.smul_apply,
      IsScalarTower.algebraMap_smul]
    rfl

theorem extract_injective : Function.Injective (extract b w n) := by
  intro f g hfg
  apply Subtype.ext
  apply b.ext
  intro j
  apply b.repr.injective
  ext i : 1
  have hf := (show degree b w n f.val from f.property) i j
  have hg := (show degree b w n g.val from g.property) i j
  by_cases hij : 2 * (numerator w n (i,j) / 2) = numerator w n (i,j)
  · have he : b.repr (f.val (b j)) i ((n + w i - w j)/2) =
        b.repr (g.val (b j)) i ((n + w i - w j)/2) := congrFun hfg ⟨(i,j),hij⟩
    rw [hf.pack, hg.pack, he]
  · rw [hf.odd_zero hij, hg.odd_zero hij]

variable [Fintype B]

def insertMatrix (v : Slot w n → A) : Matrix B B (Periodic A) :=
  Matrix.of fun i j => if h : 2 * (numerator w n (i,j) / 2) = numerator w n (i,j)
    then AddMonoidAlgebra.single (numerator w n (i,j) / 2) (v ⟨(i,j),h⟩) else 0

theorem extract_surjective : Function.Surjective (extract b w n) := by
  classical
  intro v
  let f : Module.End (Periodic A) M := (LinearMap.toMatrix b b).symm (insertMatrix w n v)
  have he (i j : B) : b.repr (f (b j)) i = insertMatrix w n v i j := by
    rw [← LinearMap.toMatrix_apply b b f]
    exact congrArg (fun C : Matrix B B (Periodic A) => C i j)
      ((LinearMap.toMatrix b b).apply_symm_apply _)
  have hf : degree b w n f := by
    intro i j
    rw [he, insertMatrix, Matrix.of_apply]
    split
    · next h => exact Mono.single _ _ h
    · exact Mono.zero _
  refine ⟨⟨f,hf⟩, ?_⟩
  funext ij
  rcases ij with ⟨⟨i,j⟩,hij⟩
  change b.repr (f (b j)) i (numerator w n (i,j)/2) = v ⟨(i,j),hij⟩
  rw [he, insertMatrix, Matrix.of_apply, dif_pos hij, AddMonoidAlgebra.single_apply, if_pos rfl]

def pieceBasis : Module.Basis (Slot w n) A (piece b w n) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (extract b w n)
    ⟨extract_injective b w n, extract_surjective b w n⟩)

#print axioms extract_injective
#print axioms extract_surjective
#print axioms pieceBasis

end
end HigherReconstruction.DiagonalWeights

