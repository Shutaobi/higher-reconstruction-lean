import HigherReconstruction.PeifferBarExtract

/-!
# Recover the two linear sections directly from the bar equation

We use the actual given map, not a chosen homotopy inverse. The first
component is read on the full even space. Its section property follows
from the H⁰ label, and the defect is forced by the length-two identity.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

open TwoTerm
namespace Decode
variable {P : Chart k A M} {Q : Chart k Λ D}
  {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M} {m : a.cycles}
  (t : Transition (source P a m) (target X Q))


theorem bars (w : List P.Idx) :
    Coeff.read Q Q (dg X) (expand (Coeff.raw P Q (coeff P Q t.f)) (word w)) =
      Coeff.read P Q (coeff P Q t.f) (insertionBar P.g (Coeff.raw P P (low a m)) (word w)) := by
  have eq : (insertionBar Q.g (Coeff.raw Q Q (dg X))).comp
      (expand (Coeff.raw P Q (coeff P Q t.f))) =
      (expand (Coeff.raw P Q (coeff P Q t.f))).comp
      (insertionBar P.g (Coeff.raw P P (low a m))) := by
    rw [expand_recover P Q _ t.grade]
    exact t.amap
  have ec := congrArg (fun L : Words k P.Idx →ₗ[k] Words k Q.Idx => corestrict.comp L) eq
  simp only [← LinearMap.comp_assoc,corestrict_insertion,corestrict_expand] at ec
  exact congrArg Q.ev (LinearMap.congr_fun ec (word w))

def section₀ : A →ₗ[k] Λ :=
  (LinearMap.fst k Λ D).comp ((first P Q t.f).comp (LinearMap.inl k A M))

def lift : A →ₗ[k] A →ₗ[k] D :=
  -(((second P Q t.f).compl₁₂ (LinearMap.inl k A M) (LinearMap.inl k A M)).compr₂
      (LinearMap.snd k Λ D))

theorem section₀_apply (x : A) : section₀ t x = (first P Q t.f (x,0)).1 := rfl
theorem lift_apply (x y : A) : lift t x y = -(second P Q t.f (x,0) (y,0)).2 := rfl

theorem section_base (i : P.E) :
    section₀ t (P.e i) = (Q.ev (t.f [.inl i])).1 := by
  rw [section₀_apply,← P.elt_left,first_base]

theorem lift_base (i j : P.E) :
    lift t (P.e i) (P.e j) = -(Q.ev (t.f [.inl i,.inl j])).2 := by
  rw [lift_apply,← P.elt_left,← P.elt_left,second_base]

theorem quotient_section : X.q.toLinearMap.comp (section₀ t) = LinearMap.id := by
  apply P.e.ext
  intro i
  rw [LinearMap.comp_apply,section_base]
  have e : X.q (Q.ev (t.f [.inl i])).1 = (P.elt (.inl i)).1 :=
    t.id0 (.inl i) rfl
  rw [P.elt_left] at e
  exact e

theorem section_unit : section₀ t 1 = 1 := by
  have e : t.f [P.u] = Finsupp.single Q.u 1 := t.strict.unit
  rw [← P.unit,section_base]
  change (Q.ev (t.f [P.u])).1 = 1
  rw [e,Coeff.evElt,Q.elt_unit]
  rfl

theorem lift_left : lift t 1 = 0 := by
  apply P.e.ext
  intro i
  have e : t.f [P.u,.inl i] = 0 := t.strict.higher _ (by exact List.mem_cons_self) (by simp)
  rw [← P.unit,lift_base]
  change -(Q.ev (t.f [P.u,.inl i])).2 = 0
  rw [e,map_zero,Prod.snd_zero,neg_zero]

theorem lift_right : (lift t).flip 1 = 0 := by
  apply P.e.ext
  intro i
  have e : t.f [.inl i,P.u] = 0 := t.strict.higher _
    (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  rw [← P.unit,LinearMap.flip_apply,lift_base]
  change -(Q.ev (t.f [.inl i,P.u])).2 = 0
  rw [e,map_zero,Prod.snd_zero,neg_zero]

theorem low_even (b : a.cycles) (x y : A) :
    (low a b).b (x,0) (y,0) = -(x*y,(0:M)) := by
  simp [low_b,product_apply,twist_apply]

theorem defect_base (i j : P.E) :
    X.bd (lift t (P.e i) (P.e j)) =
      section₀ t (P.e i) * section₀ t (P.e j) - section₀ t (P.e i * P.e j) := by
  have e := bars t [.inl i,.inl j]
  rw [Coeff.expand₂,Coeff.insert₂,P.elt_left,P.elt_left,low_even] at e
  have h₁ : (low a m).a = 0 := rfl
  simp only [h₁,LinearMap.zero_apply,map_zero,zero_add,add_zero,map_neg] at e
  have h := congrArg Prod.fst e
  change -(section₀ t (P.e i)) * section₀ t (P.e j) +
    -(X.bd (second P Q t.f (P.e i,0) (P.e j,0)).2) = -(section₀ t (P.e i * P.e j)) at h
  rw [neg_mul] at h
  rw [lift_apply,map_neg,sub_eq_add_neg,← h]
  abel

theorem defect_all (x y : A) :
    X.bd (lift t x y) = section₀ t x * section₀ t y - section₀ t (x*y) := by
  have e : (lift t).compr₂ X.bd = Extension.liftDefect (section₀ t) LinearMap.id := by
    apply P.e.ext
    intro i
    apply P.e.ext
    intro j
    exact defect_base t i j
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

def choices : X.Choice where
  σ := section₀ t
  lift x := LinearMap.congr_fun (quotient_section t) x
  unital := section_unit t
  v := lift t
  defect := defect_all t
  normL x := LinearMap.congr_fun (lift_left t) x
  normR x := LinearMap.congr_fun (lift_right t) x

#print axioms choices
end Decode
end HigherReconstruction.PeifferBar

