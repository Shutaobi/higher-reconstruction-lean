import HigherReconstruction.PeifferCountSeries
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Explicit degreewise inverse data, not an opaque invariance of H* -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open scoped Classical
universe u v
variable {k : Type u} [Field k] {K : Type v} [Field K]
  {J B : Type} [Fintype J] [Fintype B]

structure Inverse (M : Matrix B J k) (N : Matrix J B k) : Prop where
  source : N*M = 1
  target : M*N = 1

theorem inverse_iff (M : Matrix B J k) :
    Function.Bijective (Matrix.toLin' M) ↔ ∃ N, Inverse M N := by
  constructor
  · intro h
    let e := LinearEquiv.ofBijective (Matrix.toLin' M) h
    refine ⟨LinearMap.toMatrix' e.symm.toLinearMap,?_,?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.symm_apply_apply x
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
  · rintro ⟨N,h⟩
    have l : Function.LeftInverse (Matrix.toLin' N) (Matrix.toLin' M) := by
      intro x
      rw [← Matrix.toLin'_mul_apply,h.source,Matrix.toLin'_one]
      rfl
    have r : Function.RightInverse (Matrix.toLin' N) (Matrix.toLin' M) := by
      intro x
      rw [← Matrix.toLin'_mul_apply,h.target,Matrix.toLin'_one]
      rfl
    exact ⟨l.injective,r.surjective⟩

def shift (ι : k →+* K) (M : Matrix B J k) : Matrix B J K := M.map ι

theorem shift_iff (ι : k →+* K) (M : Matrix B J k) (N : Matrix J B k) :
    Inverse (shift ι M) (shift ι N) ↔ Inverse M N := by
  have a {U V : Type} [Fintype U] [Fintype V] (X : Matrix U V k) (Y : Matrix V U k) :
      shift ι X * shift ι Y = 1 ↔ X * Y = 1 := by
    have h (i j : U) : (shift ι X * shift ι Y) i j = ι ((X*Y) i j) := by
      simp only [Matrix.mul_apply,shift,Matrix.map_apply,map_sum,map_mul]
    have o (i j : U) : (1 : Matrix U U K) i j = ι ((1 : Matrix U U k) i j) := by
      simp only [Matrix.one_apply];split <;> simp
    constructor
    · intro t
      exact Matrix.ext fun i j => ι.injective (by rw [← h, t, o])
    · intro t
      exact Matrix.ext fun i j => by rw [h,t,o]
  exact ⟨fun h => ⟨(a _ _).mp h.source,(a _ _).mp h.target⟩,
    fun h => ⟨(a _ _).mpr h.source,(a _ _).mpr h.target⟩⟩

theorem Cover.matrix_entries (M : Matrix B J k) : Cover (fun L : Subfield k =>
    ∃ N, shift L.subtype N = M) := by
  refine Cover.imp (Cover.all (P := fun x : B × J => fun L : Subfield k =>
    M x.1 x.2 ∈ L) (fun _ => Cover.value _)) ?_
  intro L h
  exact ⟨fun i j => ⟨M i j,h (i,j)⟩,rfl⟩

#print axioms inverse_iff
#print axioms shift_iff
#print axioms Cover.matrix_entries

end HigherReconstruction.ContactDescent.Small

