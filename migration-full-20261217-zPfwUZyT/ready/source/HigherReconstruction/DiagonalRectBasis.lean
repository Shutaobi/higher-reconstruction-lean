import HigherReconstruction.DiagonalRectangular

/-!
# Rectangular degree pieces have a finite coordinate basis

Keeps both index systems: a probe U and Δ are not required to have
the same rank, weight vector, or basis-cardinality type.
-/

namespace HigherReconstruction.DiagonalRect
noncomputable section
open FormalDiagonalHessian DiagonalCurved DiagonalWeights
variable {A B C M N : Type*} [CommRing A] [AddCommGroup M]
    [Module (Periodic A) M]
    [AddCommGroup N] [Module (Periodic A) N] [Module A N] [IsScalarTower A (Periodic A) N]
    (b : Module.Basis B (Periodic A) M) (w : B → ℤ)
    (c : Module.Basis C (Periodic A) N) (v : C → ℤ) (n : ℤ)

def piece : Submodule A (M →ₗ[Periodic A] N) where
  carrier := {f | rect b w c v n f}
  zero_mem' := by
    intro i j
    simp only [LinearMap.zero_apply,map_zero,Finsupp.zero_apply]
    exact Mono.zero _
  add_mem' := by
    intro f g hf hg i j
    rw [LinearMap.add_apply,map_add,Finsupp.add_apply]
    exact (hf i j).add (hg i j)
  smul_mem' := by
    intro a f hf i j
    rw [LinearMap.smul_apply,← IsScalarTower.algebraMap_smul (Periodic A) a,map_smul,
      Finsupp.smul_apply,smul_eq_mul]
    have h := (Mono.base a).mul (hf i j)
    rwa [zero_add] at h

def numerator (w : B → ℤ) (v : C → ℤ) (n : ℤ) (ij : C × B) : ℤ := n + v ij.1 - w ij.2

abbrev Slot (w : B → ℤ) (v : C → ℤ) (n : ℤ) := {ij : C × B // 2 * (numerator w v n ij / 2) = numerator w v n ij}

def extract : piece b w c v n →ₗ[A] (Slot w v n → A) where
  toFun f ij := (c.repr (f.val (b ij.val.2)) ij.val.1) (numerator w v n ij.val / 2)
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

theorem extract_injective : Function.Injective (extract b w c v n) := by
  intro f g hfg
  apply Subtype.ext
  apply b.ext
  intro j
  apply c.repr.injective
  ext i : 1
  have hf := (show rect b w c v n f.val from f.property) i j
  have hg := (show rect b w c v n g.val from g.property) i j
  by_cases hij : 2 * (numerator w v n (i,j) / 2) = numerator w v n (i,j)
  · have he : c.repr (f.val (b j)) i ((n + v i - w j)/2) =
        c.repr (g.val (b j)) i ((n + v i - w j)/2) := congrFun hfg ⟨(i,j),hij⟩
    rw [hf.pack, hg.pack, he]
  · rw [hf.odd_zero hij, hg.odd_zero hij]

variable [Fintype B] [Fintype C]

def insertMatrix (p : Slot w v n → A) : Matrix C B (Periodic A) :=
  Matrix.of fun i j => if h : 2 * (numerator w v n (i,j) / 2) = numerator w v n (i,j)
    then AddMonoidAlgebra.single (numerator w v n (i,j) / 2) (p ⟨(i,j),h⟩) else 0

theorem extract_surjective : Function.Surjective (extract b w c v n) := by
  classical
  intro p
  let f : M →ₗ[Periodic A] N := (LinearMap.toMatrix b c).symm (insertMatrix w v n p)
  have he (i : C) (j : B) : c.repr (f (b j)) i = insertMatrix w v n p i j := by
    rw [← LinearMap.toMatrix_apply b c f]
    exact congrArg (fun C : Matrix C B (Periodic A) => C i j)
      ((LinearMap.toMatrix b c).apply_symm_apply _)
  have hf : rect b w c v n f := by
    intro i j
    rw [he, insertMatrix, Matrix.of_apply]
    split
    · next h => exact Mono.single _ _ h
    · exact Mono.zero _
  refine ⟨⟨f,hf⟩, ?_⟩
  funext ij
  rcases ij with ⟨⟨i,j⟩,hij⟩
  change c.repr (f (b j)) i (numerator w v n (i,j)/2) = p ⟨(i,j),hij⟩
  rw [he, insertMatrix, Matrix.of_apply, dif_pos hij, AddMonoidAlgebra.single_apply, if_pos rfl]

def pieceBasis : Module.Basis (Slot w v n) A (piece b w c v n) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (extract b w c v n)
    ⟨extract_injective b w c v n, extract_surjective b w c v n⟩)

#print axioms extract_injective
#print axioms extract_surjective
#print axioms pieceBasis

end
end HigherReconstruction.DiagonalRect
