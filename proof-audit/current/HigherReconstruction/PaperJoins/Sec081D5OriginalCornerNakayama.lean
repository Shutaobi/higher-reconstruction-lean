import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.LinearAlgebra.Prod

set_option autoImplicit false

namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
universe u v
open IsLocalRing

/-- Work on P itself, so finite generation of P suffices. A positive power of
an idempotent in m End(P) annihilates its own range by Nakayama. -/
theorem originalCornerIdempotentZero22
    {R P : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup P] [Module R P]
    [Module.Finite R P] (p : Module.End R P) (hp : IsIdempotentElem p)
    (n : ℕ) (hn : p ^ (n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R P))) :
    p = 0 := by
  rw [hp.pow_succ_eq n] at hn
  have hp2 (x : P) : p (p x) = p x := DFunLike.congr_fun hp.eq x
  have hle : (LinearMap.range (p : P →ₗ[R] P)) ≤ maximalIdeal R • (LinearMap.range (p : P →ₗ[R] P)) := by
    rintro _ ⟨x,rfl⟩
    have hmul : p (p x) ∈ maximalIdeal R • (LinearMap.range (p : P →ₗ[R] P)) := by
      refine Submodule.smul_induction_on
        (p := fun a : Module.End R P => p (a x) ∈ maximalIdeal R • (LinearMap.range (p : P →ₗ[R] P))) hn ?_ ?_
      · intro r hr a _
        change p (r • a x) ∈ _
        rw [p.map_smul]
        exact Submodule.smul_mem_smul hr (LinearMap.mem_range_self p (a x))
      · intro a b ha hb
        change p (a x + b x) ∈ _
        rw [p.map_add]
        exact (maximalIdeal R • (LinearMap.range (p : P →ₗ[R] P))).add_mem ha hb
    exact (hp2 x) ▸ hmul
  have hfg : (LinearMap.range (p : P →ₗ[R] P)).FG :=
    Module.Finite.iff_fg.mp (inferInstance : Module.Finite R (LinearMap.range (p : P →ₗ[R] P)))
  have hbot : (LinearMap.range (p : P →ₗ[R] P)) = ⊥ := by
    obtain ⟨r, hr, hh⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
      (maximalIdeal R) (LinearMap.range (p : P →ₗ[R] P)) hfg hle
    have hu : IsUnit (1 - r) := (isUnit_or_isUnit_one_sub_self r).resolve_left hr
    refine le_antisymm ?_ bot_le
    intro x hx
    apply (Submodule.mem_bot R).mpr
    apply hu.smul_bijective.1
    change (1 - r) • x = (1 - r) • (0 : P)
    rw [sub_smul, one_smul, hh x hx, sub_self, smul_zero]
  apply LinearMap.ext
  intro x
  have hx := LinearMap.mem_range_self p x
  rw [hbot] at hx
  exact (Submodule.mem_bot R).mp hx

/-- This is the actual scalar residue on one split vertex. Embedding End(P)
in End(W) is not unital; composition with this specified vertex character is. -/
def originalCornerCharacter22
    {R P W : Type u} {k : Type v} [CommRing R] [Field k]
    [AddCommGroup P] [Module R P] [AddCommGroup W] [Module R W]
    (j : P →ₗ[R] W) (s : W →ₗ[R] P) (split : s.comp j = LinearMap.id)
    (c : Module.End R W →+* k) (read : c (j.comp s) = 1) :
    Module.End R P →+* k where
  toFun a := c (j.comp (a.comp s))
  map_one' := read
  map_zero' := by
    have h : j.comp ((0 : Module.End R P).comp s) = 0 := by
      apply LinearMap.ext
      intro x
      exact j.map_zero
    rw [h,map_zero]
  map_add' a b := by
    have h : j.comp ((a+b).comp s) = j.comp (a.comp s) + j.comp (b.comp s) := by
      apply LinearMap.ext
      intro x
      exact j.map_add (a (s x)) (b (s x))
    rw [h,map_add]
  map_mul' a b := by
    have h : j.comp ((a*b).comp s) = (j.comp (a.comp s)) * (j.comp (b.comp s)) := by
      apply LinearMap.ext
      intro x
      change j (a (b (s x))) = j (a (s (j (b (s x)))))
      rw [show s (j (b (s x))) = b (s x) from DFunLike.congr_fun split _]
    rw [h,map_mul]

/-- Exact unfolded shape of NoSplit22; no import of an uninstalled KS
module. The nilpotence-mod-m condition is on EVERY element of the one
labelled corner with zero residue, not an idempotent/indecomposability axiom. -/
theorem noSplitOfOriginalCornerNil22
    {R P : Type u} {k : Type v} [CommRing R] [IsLocalRing R] [Field k]
    [AddCommGroup P] [Module R P] [Module.Finite R P]
    (χ : Module.End R P →+* k)
    (small : ∀ a : Module.End R P, χ a = 0 →
      ∃ n : ℕ, a ^ (n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R P))) :
    ∀ {L H : Type u} [AddCommGroup L] [Module R L] [AddCommGroup H] [Module R H],
      (P ≃ₗ[R] L × H) → Subsingleton L ∨ Subsingleton H := by
  intro L H _ _ _ _ f
  let q : Module.End R P := f.symm.toLinearMap.comp
    (((LinearMap.inl R L H).comp (LinearMap.fst R L H)).comp f.toLinearMap)
  have fixq (x : P) : f (q x) = ((f x).1, (0 : H)) := f.apply_symm_apply _
  have atPair (z : L × H) : f (q (f.symm z)) = (z.1,(0:H)) :=
    (fixq _).trans (congrArg (fun w : L × H => (w.1,(0:H))) (f.apply_symm_apply z))
  have hq : IsIdempotentElem q := by
    change q*q=q
    apply LinearMap.ext
    intro x
    change q (q x) = q x
    apply f.injective
    rw [fixq (q x),fixq x]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hq.map χ) with hχ|hχ
  · obtain ⟨n,hn⟩ := small q hχ
    have hz := originalCornerIdempotentZero22 q hq n hn
    left
    have zeroL (x : L) : x = 0 := by
      have q0 (t : P) : q t = 0 := DFunLike.congr_fun hz t
      have h : (0 : L × H) = (x,0) := calc
        _ = f (0:P) := f.map_zero.symm
        _ = f (q (f.symm (x,(0:H)))) := congrArg f (q0 _).symm
        _ = _ := atPair (x,0)
      exact (congrArg Prod.fst h).symm
    exact ⟨fun x y => (zeroL x).trans (zeroL y).symm⟩
  · have hχ' : χ (1-q) = 0 := by rw [map_sub,map_one,hχ,sub_self]
    obtain ⟨n,hn⟩ := small (1-q) hχ'
    have hz := originalCornerIdempotentZero22 (1-q) hq.one_sub n hn
    have ho : q = 1 := (sub_eq_zero.mp hz).symm
    right
    have zeroH (y : H) : y = 0 := by
      have q1 (t : P) : q t = t := DFunLike.congr_fun ho t
      have h : ((0:L),y) = ((0:L),(0:H)) := calc
        _ = f (f.symm ((0:L),y)) := (f.apply_symm_apply _).symm
        _ = f (q (f.symm ((0:L),y))) := congrArg f (q1 _).symm
        _ = _ := atPair (0,y)
      exact congrArg Prod.snd h
    exact ⟨fun x y => (zeroH x).trans (zeroH y).symm⟩

#print axioms originalCornerIdempotentZero22
#print axioms originalCornerCharacter22
#print axioms noSplitOfOriginalCornerNil22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
