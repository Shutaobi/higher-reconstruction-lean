import HigherReconstruction.D5GeoLatticeFibre
import HigherReconstruction.D5GeoMOVSpaces

/-!
Special and generic change of scalars for both idempotent summands.
The same comparisons work for all idempotents, independently of
how they were obtained.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]
    [Ring R] [Algebra (O K) R]

open Moment.MOV
variable {S G : Type u} [Ring S] [Algebra K S] [Ring G] [Algebra F G] [Algebra (O K) G]
    [IsScalarTower (O K) F G] (e : R) (ι : R →ₐ[O K] G)

def outMap (F : Type u) [Field F] [Algebra (O K) F] [Algebra F G] [IsScalarTower (O K) F G] :
    out (O K) e →ₗ[O K] out F (ι e) :=
  (ι.toLinearMap.comp (out (O K) e).subtype).codRestrict ((out F (ι e)).restrictScalars (O K)) (by
    intro x
    change ι e*ι x.val=ι x.val
    rw [← map_mul,show e*x.val=x.val from x.property])

theorem out_proj {T B : Type u} [CommRing T] [Ring B] [Algebra T B] (a : B) (h : a*a=a)
    (x : B) : LinearMap.mulLeft T a x ∈ out T a := by
  change a*(a*x)=a*x
  rw [← mul_assoc,h]

theorem out_span (idem : e*e=e) (full : ⊤ ≤ Submodule.span F (Set.range ι)) :
    ⊤ ≤ Submodule.span F (Set.range (outMap e ι F)) := by
  apply Lattice.span ι.toLinearMap _ _ (LinearMap.mulLeft (O K) e) (LinearMap.mulLeft F (ι e))
    (out_proj e idem) (out_proj _ (by rw [← map_mul,idem])) (fun _ hx => hx) full
  exact fun x => map_mul ι e x

theorem out_fibre [Algebra K R] [IsScalarTower K (O K) R] (idem : e*e=e)
    (f : R →ₐ[K] S) (onto : Function.Surjective f)
    (ker : ∀ x, f x=0 ↔ ∃ y, (PowerSeries.X:O K) • y=x) :
    Nonempty ((out (O K) e ⧸ atX K (out (O K) e)) ≃ₗ[K] out K (f e)) := by
  apply Lattice.fibre _ _ (LinearMap.mulLeft (O K) e) (LinearMap.mulLeft K (f e))
    (out_proj e idem) (fun _ hx => hx) (out_proj _ (by rw [← map_mul,idem])) (fun _ hx => hx)
    f.toLinearMap onto ker
  exact fun x => map_mul f e x

def intoMap (F : Type u) [Field F] [Algebra (O K) F] [Algebra F G] [IsScalarTower (O K) F G] :
    into (O K) e →ₗ[O K] into F (ι e) :=
  (ι.toLinearMap.comp (into (O K) e).subtype).codRestrict ((into F (ι e)).restrictScalars (O K)) (by
    intro x
    change ι x.val*ι e=ι x.val
    rw [← map_mul,show x.val*e=x.val from x.property])

theorem into_proj {T B : Type u} [CommRing T] [Ring B] [Algebra T B] (a : B) (h : a*a=a)
    (x : B) : LinearMap.mulRight T a x ∈ into T a := by
  change x*a*a=x*a
  rw [mul_assoc,h]

theorem into_span (idem : e*e=e) (full : ⊤ ≤ Submodule.span F (Set.range ι)) :
    ⊤ ≤ Submodule.span F (Set.range (intoMap e ι F)) := by
  apply Lattice.span ι.toLinearMap _ _ (LinearMap.mulRight (O K) e) (LinearMap.mulRight F (ι e))
    (into_proj e idem) (into_proj _ (by rw [← map_mul,idem])) (fun _ hx => hx) full
  exact fun x => map_mul ι x e

theorem into_fibre [Algebra K R] [IsScalarTower K (O K) R] (idem : e*e=e)
    (f : R →ₐ[K] S) (onto : Function.Surjective f)
    (ker : ∀ x, f x=0 ↔ ∃ y, (PowerSeries.X:O K) • y=x) :
    Nonempty ((into (O K) e ⧸ atX K (into (O K) e)) ≃ₗ[K] into K (f e)) := by
  apply Lattice.fibre _ _ (LinearMap.mulRight (O K) e) (LinearMap.mulRight K (f e))
    (into_proj e idem) (fun _ hx => hx) (into_proj _ (by rw [← map_mul,idem])) (fun _ hx => hx)
    f.toLinearMap onto ker
  exact fun x => map_mul f x e


end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
