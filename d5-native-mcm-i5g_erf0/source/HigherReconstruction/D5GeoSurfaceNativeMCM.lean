import HigherReconstruction.D5GeoSurfaceNativeColumns
import HigherReconstruction.HOTest
import HigherReconstruction.HKDepth
import HigherReconstruction.GMSummand
import HigherReconstruction.GHPrimitive

/-!
Finiteness, the actual central regular pair, and absence of free summands
for the same five ordinary columns. This is independent of any census.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction

open Edge Disk GenericDoubleRoot Singular Affine
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Cech BalancedModel Chart IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars central_local

universe u
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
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

local notation "Z₀" => centralRing K
local notation "x₀" => overRing c (Local.dy c)
local notation "y₀" => overRing c (Local.dz c)

include q in
theorem SurfaceData.native_finite_depth_nonfree (h : SurfaceData s A) (m : Matches s φ)
    (p : Presented D) (no : IsEmpty (Corner (Local.BaseRing c) M)) :
    ∀ i, Module.Finite Z₀ (A i) ∧ Depth.AtLeast Z₀ (A i) 2 ∧ ¬ Module.Free Z₀ (A i) := by
  obtain ⟨_,e,_,_,_,_,ind,_⟩ := SurfaceData.native_modules U q h m p no
  obtain ⟨finite,weak⟩ := U.surface.depth_coker (surf_regular K) (central_pair c)
  letI : Module.Finite Z₀ U.surface.Coker := finite
  have noQ : IsEmpty (Corner Z₀ U.surface.Coker) := surface_no_free U q no
  have maxs : ∀ a ∈ ([y₀,x₀] : List Z₀), a ∈ maximalIdeal Z₀ := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact central_max (Local.in_maximal c (Local.dz c) (by simp))
    · exact central_max (Local.in_maximal c (Local.dy c) (by simp))
  intro i
  let up : A i →ₗ[Z₀] U.surface.Coker :=
    e.symm.toLinearMap.comp (LinearMap.single Z₀ A i)
  let dn : U.surface.Coker →ₗ[Z₀] A i := (LinearMap.proj i).comp e.toLinearMap
  have split : dn.comp up = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e (e.symm (Pi.single i x)) i = x
    rw [e.apply_symm_apply,Pi.single_eq_same]
  have read (x : A i) : dn (up x) = x := LinearMap.congr_fun split x
  letI : Module.Finite Z₀ (A i) := Module.Finite.of_surjective dn (fun x => ⟨up x,read x⟩)
  letI : Nontrivial (A i) := (ind i).1
  have weak_i : Depth.Weak (A i) [y₀,x₀] := Depth.Trace.retract up dn split _ weak
  refine ⟨inferInstance,⟨[y₀,x₀],rfl,maxs,Depth.Trace.regular_of_weak maxs weak_i⟩,?_⟩
  intro free
  letI : Module.Free Z₀ (A i) := free
  obtain ⟨v,w,hw⟩ := Restriction.line (R:=Z₀) (N:=A i)
  apply noQ.false
  refine ⟨w.comp dn,up.comp v,?_⟩
  intro x
  change w (dn (up (v x))) = x
  rw [read]
  exact LinearMap.congr_fun hw x

#print axioms SurfaceData.native_finite_depth_nonfree
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
