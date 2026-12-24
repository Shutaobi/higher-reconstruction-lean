import HigherReconstruction.PaperJoins.Sec081D5PhysicalKSClassification
import HigherReconstruction.GHPrimitive

/-! The genuine split physical vertices, all basic in the SAME End(V₀),
are individually finite indecomposable and nonfree off the structural vertex.
No independent McKay frame and no assumption on their rank profile. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Summands
universe u v

variable {R W : Type u} [CommRing R] [IsLocalRing R]
  [AddCommGroup W] [Module R W]
  {I : Type v}
  (P : I→Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  (inc : ∀ i, P i →ₗ[R] W) (pr : ∀ i, W →ₗ[R] P i)
  (split : ∀ i,(pr i).comp (inc i)=LinearMap.id)
  (basic : Basic (fun i => (inc i).comp (pr i)))

omit [IsLocalRing R] in
include split basic in
private theorem actualPhysicalPrimitiveIdentity81 (i : I) :
    Primitive (1 : Module.End R (P i)) := by
  have s (x : P i) : pr i (inc i x)=x := DFunLike.congr_fun (split i) x
  let up (f : Module.End R (P i)) : Module.End R W := (inc i).comp (f.comp (pr i))
  have uinj : Function.Injective up := by
    intro a b hab
    apply LinearMap.ext
    intro x
    have h : inc i (a (pr i (inc i x)))=inc i (b (pr i (inc i x))) :=
      DFunLike.congr_fun hab (inc i x)
    rw [s] at h
    have eh := congrArg (pr i) h
    simpa only [s] using eh
  have u0 : up 0=0 := by
    apply LinearMap.ext
    intro x
    exact (inc i).map_zero
  have u1 : up 1=(inc i).comp (pr i) := rfl
  have umul (a b : Module.End R (P i)) : up (a*b)=up a*up b := by
    apply LinearMap.ext
    intro x
    change inc i (a (b (pr i x)))=inc i (a (pr i (inc i (b (pr i x)))))
    rw [s]
  refine ⟨one_mul _,?_,?_⟩
  · intro h
    apply (basic.1 i).2.1
    change (inc i).comp (pr i)=0
    rw [←u1,h,u0]
  · intro p hp
    have hpiece : Piece ((inc i).comp (pr i)) (up p) := by
      rw [←u1]
      refine ⟨?_,?_,?_⟩
      · rw [←umul,hp.1]
      · rw [←umul,one_mul]
      · rw [←umul,mul_one]
    rcases (basic.1 i).2.2 _ hpiece with h|h
    · exact Or.inl (uinj (h.trans u0.symm))
    · exact Or.inr (uinj (h.trans u1.symm))

omit [IsLocalRing R] in
private theorem actualNoSplitOfPrimitiveIdentity81 {V : Type u}
    [AddCommGroup V] [Module R V] (prim : Primitive (1 : Module.End R V)) :
    NoSplit22 R V := by
  intro L H _ _ _ _ f
  let q : Module.End R V := f.symm.toLinearMap.comp
    (((LinearMap.inl R L H).comp (LinearMap.fst R L H)).comp f.toLinearMap)
  have fixq (x : V) : f (q x)=((f x).1,(0:H)) := f.apply_symm_apply _
  have atPair (z : L×H) : f (q (f.symm z))=(z.1,(0:H)) :=
    (fixq _).trans (congrArg (fun w : L×H => (w.1,(0:H))) (f.apply_symm_apply z))
  have hq : q*q=q := by
    apply LinearMap.ext
    intro x
    change q (q x)=q x
    apply f.injective
    rw [fixq (q x),fixq x]
  rcases prim.2.2 q ⟨hq,one_mul _,mul_one _⟩ with hz|ho
  · left
    have zeroL (x : L) : x=0 := by
      have q0 (t : V) : q t=0 := DFunLike.congr_fun hz t
      have h : (0:L×H)=(x,0) := calc
        _=f (0:V) := f.map_zero.symm
        _=f (q (f.symm (x,(0:H)))) := congrArg f (q0 _).symm
        _=_ := atPair (x,0)
      exact (congrArg Prod.fst h).symm
    exact ⟨fun x y => (zeroL x).trans (zeroL y).symm⟩
  · right
    have zeroH (y : H) : y=0 := by
      have q1 (t : V) : q t=t := DFunLike.congr_fun ho t
      have h : ((0:L),y)=((0:L),(0:H)) := calc
        _=f (f.symm ((0:L),y)) := (f.apply_symm_apply _).symm
        _=f (q (f.symm ((0:L),y))) := congrArg f (q1 _).symm
        _=_ := atPair (0,y)
      exact congrArg Prod.snd h
    exact ⟨fun x y => (zeroH x).trans (zeroH y).symm⟩

omit [IsLocalRing R] in
include split basic in
/-- Native pairwise distinction follows from the exact SAME projectors, even
before choosing an ordinary ADE classification or names on the central McKay. -/
private theorem actualPhysicalBasicSeparated81 {i j : I} (f : P i ≃ₗ[R] P j) : i=j := by
  let a : Module.End R W := (inc j).comp (f.toLinearMap.comp (pr i))
  let b : Module.End R W := (inc i).comp (f.symm.toLinearMap.comp (pr j))
  have ab : a*b=(inc j).comp (pr j) := by
    apply LinearMap.ext
    intro x
    change inc j (f (pr i (inc i (f.symm (pr j x)))))=inc j (pr j x)
    rw [show pr i (inc i (f.symm (pr j x)))=f.symm (pr j x) from DFunLike.congr_fun (split i) _,f.apply_symm_apply]
  have ba : b*a=(inc i).comp (pr i) := by
    apply LinearMap.ext
    intro x
    change inc i (f.symm (pr j (inc j (f (pr i x)))))=inc i (pr i x)
    rw [show pr j (inc j (f (pr i x)))=f (pr i x) from DFunLike.congr_fun (split j) _,f.symm_apply_apply]
  exact basic.2 i j ⟨b,a,ba,ab⟩

include split basic in
/-- Each actual non-structural vertex is finite, indecomposable and nonfree.
This supplies the genuine input to the central D₅ ordinary classification;
it does not identify the threefold total space with a surface. -/
theorem actualPhysicalBasicFiniteNonfreeNoSplit81 [Module.Finite R W]
    (e0 : I) (free0 : R ≃ₗ[R] P e0) (i : I) (hne : i≠e0) :
    Module.Finite R (P i) ∧ (¬ Module.Free R (P i)) ∧ NoSplit22 R (P i) := by
  have hs (x : P i) : pr i (inc i x)=x := DFunLike.congr_fun (split i) x
  letI hf : Module.Finite R (P i) := Module.Finite.of_surjective (pr i) (fun x => ⟨inc i x,hs x⟩)
  have prim := actualPhysicalPrimitiveIdentity81 P inc pr split basic i
  refine ⟨hf,?_,actualNoSplitOfPrimitiveIdentity81 prim⟩
  intro hfrees
  letI : Module.Free R (P i) := hfrees
  obtain ⟨v,w,vw,wv⟩ := Restriction.rank_one (1 : Module.End R (P i)) prim
  let fi : P i ≃ₗ[R] R := LinearEquiv.ofLinear w v wv vw
  exact hne (actualPhysicalBasicSeparated81 P inc pr split basic (fi.trans free0))

#print axioms actualPhysicalPrimitiveIdentity81
#print axioms actualPhysicalBasicSeparated81
#print axioms actualPhysicalBasicFiniteNonfreeNoSplit81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
