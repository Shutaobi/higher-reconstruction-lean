import HigherReconstruction.HHBarCharPolyClass

/-! The relative Morita input in explicit cochains, and its consequences.
Restriction-surjectivity is at class level. No choice of a prescribed
representative is demanded, even at object zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}


variable {W : Odd D}

def restrictZ (z : Relative W p) (i : Bool) : PolyZ D p :=
  ⟨z.restriction i,read_finite z i⟩

theorem restrictZ_specialize (z : Relative W p) (i : Bool) (t : k) :
    (restrictZ z i).specialize t = fiber z i t := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨M,hM⟩ := (restrictZ z i).co.eventually_value t v
  obtain ⟨N,hN⟩ := eventually_value z i t v
  have e : ((restrictZ z i).co.partialValue t (max M N)).val =
      (partialValue z i t (max M N)).val := by
    rw [PolyZ.sum]
    change _ = (D.bar.cycles p).subtype (∑ r ∈ Finset.range (max M N),t^r • z.restriction i r)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun r _ => (map_smul (D.bar.cycles p).subtype _ _).symm)
  change (restrictZ z i).co.fiberMap t v = fiberMap z i t v
  rw [← hM _ (le_max_left M N),← hN _ (le_max_right M N),e]

def constantZ (x : D.bar.cycles p) : PolyZ D p where
  z r := if r = 0 then x else 0
  finite := by
    intro w
    refine ⟨1,fun r hr => ?_⟩
    rw [if_neg (by omega),read]
    simp

theorem constantZ_specialize (x : D.bar.cycles p) (t : k) :
    (constantZ x).specialize t = x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨N,hN⟩ := (constantZ x).co.eventually_value t v
  change (constantZ x).co.fiberMap t v = _
  rw [←hN (N+1) (Nat.le_succ N),PolyZ.sum,Finset.sum_eq_single 0]
  · simp [constantZ]
  · intro r _ hr
    simp [constantZ,hr]
  · simp

def RestrictionOnto (W : Odd D) : Prop :=
  ∀ p : ℤ, ∀ x : PolyZ D p, ∃ z : Relative W p, (restrictZ z false).same x

theorem launch (h : RestrictionOnto W) (x : D.bar.cycles p) :
    ∃ z : Relative W p, Extends z (D.bar.cls p x) ∧ ∀ t : k,
      D.bar.cls p (fiber z false t) = D.bar.cls p x := by
  obtain ⟨z,e⟩ := h p (constantZ x)
  refine ⟨z,?_,?_⟩
  · intro r
    have a := PolyZ.same_coeff _ _ e r
    change D.bar.cls p ((restrictZ z false).z r) = _
    rw [a]
    change D.bar.cls p (if r=0 then x else 0) = _
    split <;> simp
  · intro t
    have a := PolyZ.same_specialize _ _ e t
    rwa [restrictZ_specialize,constantZ_specialize] at a

theorem lifts (h : RestrictionOnto W) (x : D.bar.HH p) :
    ∃ z : Relative W p, Extends z x ∧ ∀ t : k, D.bar.cls p (fiber z false t) = x := by
  obtain ⟨y,rfl⟩ := D.bar.cls_surjective p x
  exact launch h y

#print axioms restrictZ_specialize
#print axioms launch
#print axioms lifts
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
