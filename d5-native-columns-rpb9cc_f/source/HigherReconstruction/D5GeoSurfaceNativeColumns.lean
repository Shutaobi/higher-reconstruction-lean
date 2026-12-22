import HigherReconstruction.PeifferNodeBasic
import HigherReconstruction.D5GeoSurfaceFreeKernel
import Mathlib.LinearAlgebra.Pi

/-!
The literal diagonal ranges in the chosen surface model, using the
existing product-based indecomposability criterion. No census of other
modules or classification of MCM modules is asserted.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

open Summands FiniteQuotient FiniteQuotient.Recognition.Periodic
open HigherReconstruction.ResidueDual.Node
universe u

namespace Restriction.NativeColumns

variable {R N L T : Type u} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] [AddCommGroup T] [Module R T]

theorem split_indecomp {a : Module.End R N} (prim : Primitive a)
    (up : L →ₗ[R] N) (dn : N →ₗ[R] L) (read : ∀ x, dn (up x)=x)
    (cut : up.comp dn = a) : Indecomp R L := by
  have write (x : N) : a x = up (dn x) := (LinearMap.congr_fun cut x).symm
  haveI : Nontrivial L := by
    by_contra! h
    apply prim.2.1
    apply LinearMap.ext
    intro x
    change a x = 0
    rw [write x,Subsingleton.elim (dn x) 0,map_zero]
  apply indecomp_of_idem
  intro f hf
  let b : Module.End R N := up.comp (f.comp dn)
  have act (x : N) : b x = up (f (dn x)) := rfl
  have self (x : L) : f (f x)=f x := LinearMap.congr_fun hf x
  have h : Piece a b := by
    refine ⟨?_,?_,?_⟩
    · apply LinearMap.ext
      intro x
      change b (b x)=b x
      simp only [act,read,self]
    · apply LinearMap.ext
      intro x
      change a (b x)=b x
      simp only [write,act,read]
    · apply LinearMap.ext
      intro x
      change b (a x)=b x
      simp only [write,act,read]
  rcases prim.2.2 b h with hz | he
  · left
    apply LinearMap.ext
    intro x
    have v := congrArg dn (LinearMap.congr_fun hz (up x))
    simpa only [act,read,LinearMap.zero_apply,map_zero] using v
  · right
    apply LinearMap.ext
    intro x
    have v := congrArg dn (LinearMap.congr_fun he (up x))
    exact (show f x = x from by simpa only [act,read,write] using v)

theorem split_same {a b : Module.End R N}
    (up : L →ₗ[R] N) (dn : N →ₗ[R] L) (read : ∀ x, dn (up x)=x)
    (cut : up.comp dn = a)
    (up' : T →ₗ[R] N) (dn' : N →ₗ[R] T) (read' : ∀ x, dn' (up' x)=x)
    (cut' : up'.comp dn' = b) (s : L ≃ₗ[R] T) :
    Same a b := by
  refine ⟨up.comp (s.symm.toLinearMap.comp dn'),up'.comp (s.toLinearMap.comp dn),?_,?_⟩
  · apply LinearMap.ext
    intro x
    change up (s.symm (dn' (up' (s (dn x))))) = a x
    rw [read',s.symm_apply_apply]
    exact LinearMap.congr_fun cut x
  · apply LinearMap.ext
    intro x
    change up' (s (dn (up (s.symm (dn' x))))) = b x
    rw [read,s.apply_symm_apply]
    exact LinearMap.congr_fun cut' x

theorem split_range {a : Module.End R N}
    (up : L →ₗ[R] N) (dn : N →ₗ[R] L) (read : ∀ x, dn (up x)=x)
    (cut : up.comp dn = a) : Nonempty (LinearMap.range a ≃ₗ[R] L) := by
  have write (x : N) : a x = up (dn x) := (LinearMap.congr_fun cut x).symm
  have eq : LinearMap.range a = LinearMap.range up := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨dn y,(write y).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨up y,by rw [write,read]⟩
  rw [eq]
  exact ⟨(LinearEquiv.ofInjective up (Function.LeftInverse.injective read)).symm⟩

#print axioms split_indecomp
#print axioms split_same
#print axioms split_range
end Restriction.NativeColumns

namespace GeometryMap.Reduction

open Edge Disk GenericDoubleRoot Singular Affine
open FiniteQuotient.Standard Cech BalancedModel Chart
open Restriction.NativeColumns
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

variable {K : Type u} [Field K] [CharZero K] {c : K}
  {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
  [Module K M] [IsScalarTower K (Local.BaseRing c) M]
  [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
  {s : Symbols (Stable (Local.BaseRing c) M)}
  {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]
  {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
  {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c}
  (U : Model c M) (q : U.actualCut)

include q in
theorem SurfaceData.native_modules (h : SurfaceData s A) (m : Matches s φ)
    (p : Presented D) (no : IsEmpty (Corner (Local.BaseRing c) M)) :
    ∃ (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P)
      (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i))
      (a : V → Module.End (centralRing K) U.surface.Coker),
      (∀ i, θ (Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) (a i)) = D.E i) ∧
      (∀ i y j, e (a i y) j = if j=i then e y j else 0) ∧
      (∀ i, Nonempty (LinearMap.range (a i) ≃ₗ[centralRing K] A i)) ∧
      (∀ i, Indecomp (centralRing K) (A i)) ∧
      ∀ i j, i ≠ j → IsEmpty (A i ≃ₗ[centralRing K] A j) := by
  obtain ⟨θ,e,a,bas,marked,coords⟩ := SurfaceData.native_basic U q h m p no
  let up (i : V) : A i →ₗ[centralRing K] U.surface.Coker :=
    e.symm.toLinearMap.comp (LinearMap.single (centralRing K) A i)
  let dn (i : V) : U.surface.Coker →ₗ[centralRing K] A i := (LinearMap.proj i).comp e.toLinearMap
  have read (i : V) (x : A i) : dn i (up i x)=x := by
    change e (e.symm (Pi.single i x)) i = x
    rw [e.apply_symm_apply,Pi.single_eq_same]
  have cut (i : V) : (up i).comp (dn i) = a i := by
    apply LinearMap.ext
    intro y
    apply e.injective
    funext j
    change e (e.symm (Pi.single i (e y i))) j = e (a i y) j
    rw [e.apply_symm_apply,coords i y j]
    by_cases z : j=i
    · subst j
      rw [Pi.single_eq_same,if_pos rfl]
    · rw [Pi.single_eq_of_ne z,if_neg z]
  refine ⟨θ,e,a,marked,coords,fun i => split_range (up i) (dn i) (read i) (cut i),
    fun i => split_indecomp (bas.1 i) (up i) (dn i) (read i) (cut i),?_⟩
  intro i j ne
  exact ⟨fun s => ne (bas.2 i j (split_same (up i) (dn i) (read i) (cut i)
    (up j) (dn j) (read j) (cut j) s))⟩

#print axioms SurfaceData.native_modules
end GeometryMap.Reduction
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
end
