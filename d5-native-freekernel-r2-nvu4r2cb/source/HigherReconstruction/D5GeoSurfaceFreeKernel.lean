import HigherReconstruction.PeifferThrough
import HigherReconstruction.GHPrimitive
import HigherReconstruction.HKSurface
import HigherReconstruction.HDFibre
import HigherReconstruction.HDProject
import HigherReconstruction.HIIdentify
import HigherReconstruction.D5GeoCentralFreeReduction
import HigherReconstruction.D5GeoSurfaceArrowIdeal

/-!
A nonzero idempotent in the exact finite-free ideal splits a rank-one
free summand. For the chosen surface cut this is impossible by lifting,
so basicness of the literal special presentation reflects to the original
labelled surface-module projectors, without any McKay classification.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

open Summands FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u

namespace Restriction.FreeKernel

variable {R N P : Type u} [CommRing R] [IsLocalRing R]
  [AddCommGroup N] [Module R N] [Ring P]

theorem corner_of_viaFree (a : Module.End R N) (ha : a*a = a) (ne : a ≠ 0)
    (h : ViaFree a) : Nonempty (Corner R N) := by
  obtain ⟨F,gF,mF,fF,nF,b,c,hbc⟩ := h
  letI : AddCommGroup F := gF
  letI : Module R F := mF
  letI : Module.Free R F := fF
  letI : Module.Finite R F := nF
  let A := LinearMap.range a
  let inc : A →ₗ[R] N := A.subtype
  let cut : N →ₗ[R] A := a.rangeRestrict
  have block (x : N) : a (a x) = a x := LinearMap.congr_fun ha x
  have read (x : A) : a (inc x) = inc x := by
    rcases x with ⟨_,y,rfl⟩
    exact block y
  have cut_inc : cut.comp inc = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (read x)
  let up : A →ₗ[R] F := b.comp inc
  let down : F →ₗ[R] A := cut.comp c
  have du : down.comp up = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change a (c (b (inc x))) = inc x
    simp only [hbc,read]
  letI : Module.Finite R A := Module.Finite.of_surjective down (fun x =>
    ⟨up x,LinearMap.congr_fun du x⟩)
  letI : Module.Projective R A := Module.Projective.of_split up down du
  letI : Module.Free R A := free_projective
  haveI : Nontrivial A := by
    by_contra! ht
    apply ne
    exact LinearMap.ext fun x => congrArg inc (Subsingleton.elim (cut x) 0)
  obtain ⟨v,w,hw⟩ := Restriction.line (R:=R) (N:=A)
  refine ⟨⟨w.comp cut,inc.comp v,?_⟩⟩
  intro x
  have h : cut (inc (v x)) = v x := LinearMap.congr_fun cut_inc (v x)
  change w (cut (inc (v x))) = x
  rw [h]
  exact LinearMap.congr_fun hw x

theorem idempotent_kernel (no : IsEmpty (Corner R N)) {a : Module.End R N}
    (h : a*a = a) (z : Ideal.Quotient.mk (freeIdeal R N) a = 0) : a=0 := by
  by_contra ne
  exact (corner_of_viaFree a h ne ((stable_zero a).mp z)).elim no.false

theorem ordinary_basic {I : Type*} (no : IsEmpty (Corner R N))
    (θ : Stable R N ≃+* P) (f : I → Module.End R N)
    (hf : ∀ i, f i * f i = f i)
    (b : Basic (fun i => θ (Ideal.Quotient.mk (freeIdeal R N) (f i)))) : Basic f := by
  let α : Module.End R N →+* P := θ.toRingHom.comp (Ideal.Quotient.mk (freeIdeal R N))
  have bα : Basic (fun i => α (f i)) := b
  have kill (x : Module.End R N) (hx : x*x=x) (h : α x=0) : x=0 := by
    apply idempotent_kernel no hx
    exact θ.injective (h.trans (map_zero θ).symm)
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨hf i,?_,?_⟩
    · intro h
      apply (bα.1 i).2.1
      exact (congrArg α h).trans (map_zero α)
    · intro x hx
      have h' : Piece (α (f i)) (α x) := by
        unfold Piece
        rw [←map_mul,←map_mul,←map_mul,hx.1,hx.2.1,hx.2.2]
        exact ⟨rfl,rfl,rfl⟩
      rcases (bα.1 i).2.2 _ h' with h | h
      · exact Or.inl (kill x hx.1 h)
      · right
        have s : (f i-x)*(f i-x) = f i-x := by
          rw [sub_mul,mul_sub,mul_sub,hf i,hx.2.1,hx.2.2,hx.1,sub_self,sub_zero]
        exact (sub_eq_zero.mp (kill _ s (by rw [map_sub,h,sub_self]))).symm
  · rintro i j ⟨x,y,hx,hy⟩
    exact bα.2 i j ⟨α x,α y,by rw [←map_mul,hx],by rw [←map_mul,hy]⟩

#print axioms corner_of_viaFree
#print axioms idempotent_kernel
#print axioms ordinary_basic
end Restriction.FreeKernel

namespace GeometryMap.Reduction

open Edge Disk GenericDoubleRoot Singular Affine
open FiniteQuotient.Standard Cech BalancedModel Chart
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars central_local
set_option maxRecDepth 8000
set_option maxHeartbeats 6500000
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
theorem SurfaceData.native_basic (h : SurfaceData s A) (m : Matches s φ)
    (p : Presented D) (no : IsEmpty (Corner (Local.BaseRing c) M)) :
    ∃ (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P)
      (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i))
      (a : V → Module.End (centralRing K) U.surface.Coker),
      Basic a ∧
      (∀ i, θ (Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) (a i)) = D.E i) ∧
      (∀ i y j, e (a i y) j = if j=i then e y j else 0) := by
  obtain ⟨θ,r⟩ := U.identifies q (after_deletion h.forget).1 m p
  obtain ⟨e,z,hz,coords⟩ := (h.wired U q).projectors m
  let a : V → Module.End (centralRing K) U.surface.Coker :=
    fun i => U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles (z i))
  have d (i : V) (y : U.surface.Coker) (j : V) :
      e (a i y) j = if j=i then e y j else 0 := coords i y j
  have idem (i : V) : a i * a i = a i := by
    apply LinearMap.ext
    intro y
    apply e.injective
    funext j
    change e (a i (a i y)) j = e (a i y) j
    rw [d i (a i y) j]
    by_cases hi : j=i
    · rw [if_pos hi]
    · rw [if_neg hi,d i y j,if_neg hi]
  have marks (i : V) :
      θ (Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) (a i)) = D.E i := by
    calc
      _ = MF.Even.spec (Fibre.actual K) (U.markedEven φ) (U.reducedEven.transport θ)
          ((U.markedEven φ).classes.q (z i)) :=
        (U.compatible (φ:=φ) (θ:=θ) (z i)).symm
      _ = _ := by
        rw [hz i]
        exact r.2.2.1 i
  have st : Basic (fun i => θ (Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) (a i))) := by
    rw [show (fun i => θ (Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) (a i))) =
      D.E from funext marks]
    exact Relabel.Surface.basic p
  exact ⟨θ,e,a,Restriction.FreeKernel.ordinary_basic (surface_no_free U q no) θ.toRingEquiv a idem st,
    marks,d⟩

#print axioms SurfaceData.native_basic
end GeometryMap.Reduction
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
end
