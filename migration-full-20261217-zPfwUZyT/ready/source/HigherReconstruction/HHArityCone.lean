import HigherReconstruction.CoefficientVanishing

/-!
# The arity comparison in §4, Eq. (4.2): actual mapping cones

An integer-indexed cochain system is not assumed bounded.  The three consecutive
terms starting at p define the existing Coefficients.Slice; its H is in degree
p+1.  We construct the induced morphism on the quotient of cycles, the mapping
cone with the source shifted by one, and both local comparison implications.
No assertion of exactness or quasi-isomorphism is part of the data.
-/

namespace HigherReconstruction.HHArityCone
open Spine.Coefficients

noncomputable section
universe u v

/-- The argument of slice is the degree of its first, not middle, term. -/
structure System where
  V : ℤ → Type u
  [add : ∀ p, AddCommGroup (V p)]
  d : ∀ p, V p →+ V (p+1)
  sq : ∀ p x, d (p+1) (d p x) = 0

attribute [instance] System.add

namespace System

def slice (X : System) (p : ℤ) : Slice where
  C := X.V p
  D := X.V (p+1)
  E := X.V ((p+1)+1)
  d := X.d p
  next := X.d (p+1)
  square := X.sq p

abbrev H (X : System) (p : ℤ) := (X.slice p).H

structure Hom (X : System.{u}) (Y : System.{v}) where
  app : ∀ p, X.V p →+ Y.V p
  comm : ∀ p x, app (p+1) (X.d p x) = Y.d p (app p x)

namespace Hom
variable {X : System.{u}} {Y : System.{v}} (F : X.Hom Y)

def sliceMap (p : ℤ) : Map (X.slice p) (Y.slice p) where
  low := F.app p
  mid := F.app (p+1)
  high := F.app ((p+1)+1)
  comm := F.comm p
  commNext := F.comm (p+1)

def cycles (p : ℤ) : (X.d (p+1)).ker →+ (Y.d (p+1)).ker where
  toFun z := ⟨F.app (p+1) z.val, AddMonoidHom.mem_ker.mpr (by
    rw [← F.comm, AddMonoidHom.mem_ker.mp z.property, map_zero])⟩
  map_zero' := Subtype.ext (map_zero (F.app _))
  map_add' x y := Subtype.ext (map_add (F.app _) _ _)

theorem maps_boundaries (p : ℤ) :
    (X.slice p).boundary.range ≤
    (Y.slice p).boundary.range.comap (F.cycles p) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨F.app p x, Subtype.ext (F.comm p x).symm⟩

/-- Not an abstract isomorphism: the actual map induced by F. -/
def onH (p : ℤ) : X.H p →+ Y.H p :=
  QuotientAddGroup.map _ _ (F.cycles p) (F.maps_boundaries p)

theorem onH_mk (p : ℤ) (x : (X.d (p+1)).ker) :
    F.onH p (x : X.H p) = (F.cycles p x : Y.H p) :=
  QuotientAddGroup.map_mk _ _ _ _ _

/-- Injectivity only needs reflection of boundaries on cycles. -/
theorem injective_iff (p : ℤ) : Function.Injective (F.onH p) ↔
    ∀ x, X.d (p+1) x = 0 → ∀ w, Y.d p w = F.app (p+1) x →
      ∃ v, X.d p v = x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro inj x hx w hw
    let z : (X.d (p+1)).ker := ⟨x, AddMonoidHom.mem_ker.mpr hx⟩
    have ze : F.onH p (z : X.H p) = 0 := by
      rw [F.onH_mk]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, Subtype.ext hw⟩
    obtain ⟨v, hv⟩ := (QuotientAddGroup.eq_zero_iff z).mp (inj _ ze)
    exact ⟨v, congrArg Subtype.val hv⟩
  · intro h a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      rw [F.onH_mk, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
      rintro ⟨w, hw⟩
      obtain ⟨v, hv⟩ := h x.val (AddMonoidHom.mem_ker.mp x.property) w
        (congrArg Subtype.val hw)
      exact ⟨v, Subtype.ext hv⟩

/-- Surjectivity lifts a cycle modulo an actual primitive downstairs. -/
theorem surjective_iff (p : ℤ) : Function.Surjective (F.onH p) ↔
    ∀ y, Y.d (p+1) y = 0 → ∃ x w, X.d (p+1) x = 0 ∧
      Y.d p w + F.app (p+1) x = y := by
  constructor
  · intro sur y hy
    let z : (Y.d (p+1)).ker := ⟨y, AddMonoidHom.mem_ker.mpr hy⟩
    obtain ⟨a, ha⟩ := sur (z : Y.H p)
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      rw [F.onH_mk, QuotientAddGroup.eq] at ha
      obtain ⟨w, hw⟩ := ha
      have e : Y.d p w = -F.app (p+1) x.val + y := congrArg Subtype.val hw
      exact ⟨x.val, w, AddMonoidHom.mem_ker.mp x.property, by rw [e]; abel⟩
  · intro h b
    induction b using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, w, hx, hw⟩ := h y.val (AddMonoidHom.mem_ker.mp y.property)
      let z : (X.d (p+1)).ker := ⟨x, AddMonoidHom.mem_ker.mpr hx⟩
      refine ⟨(z : X.H p), ?_⟩
      rw [F.onH_mk, QuotientAddGroup.eq]
      refine ⟨w, Subtype.ext ?_⟩
      change Y.d p w = -F.app (p+1) x + (show Y.V (p+1) from y.val)
      rw [← hw, add_comm (Y.d p w), neg_add_cancel_left]

/-- Convention Cone(F)^p = Y^p × X^(p+1). -/
def coneD (p : ℤ) : Y.V p × X.V (p+1) →+ Y.V (p+1) × X.V ((p+1)+1) where
  toFun z := (Y.d p z.1 + F.app (p+1) z.2, -X.d (p+1) z.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    · simp only [Prod.snd_add, map_add, neg_add]

theorem coneD_sq (p : ℤ) (z : Y.V p × X.V (p+1)) :
    F.coneD (p+1) (F.coneD p z) = 0 := by
  change (Y.d (p+1) (Y.d p z.1 + F.app (p+1) z.2) +
    F.app ((p+1)+1) (-X.d (p+1) z.2), -X.d ((p+1)+1) (-X.d (p+1) z.2)) = 0
  simp [map_add, map_neg, F.comm, Y.sq, X.sq]

def cone : System where
  V p := Y.V p × X.V (p+1)
  d := F.coneD
  sq := F.coneD_sq

/-- Only surjectivity at p+1 and injectivity at p+2 are needed here. -/
theorem cone_exact (p : ℤ) (sur : Function.Surjective (F.onH p))
    (inj : Function.Injective (F.onH (p+1))) : (F.cone.slice p).Exact := by
  rintro ⟨y, x⟩ h
  change (Y.d (p+1) y + F.app ((p+1)+1) x, -X.d ((p+1)+1) x) = 0 at h
  have hy : Y.d (p+1) y + F.app ((p+1)+1) x = 0 := congrArg Prod.fst h
  have hx : X.d ((p+1)+1) x = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
  obtain ⟨w, hw⟩ := (F.injective_iff (p+1)).mp inj x hx (-y) (by
    rw [map_neg]; exact (neg_eq_iff_add_eq_zero.mpr hy))
  have hc : Y.d (p+1) (y + F.app (p+1) w) = 0 := by
    rw [map_add, ← F.comm, hw, hy]
  obtain ⟨u, v, hu, hv⟩ := (F.surjective_iff p).mp sur _ hc
  refine ⟨(v, u-w), ?_⟩
  change (Y.d p v + F.app (p+1) (u - w), -X.d (p+1) (u - w)) = (y, x)
  rw [map_sub, map_sub, hu, hw, zero_sub, neg_neg, ← add_sub_assoc, hv, add_sub_cancel_right]

theorem surjective_of_cone_exact (p : ℤ) (ex : (F.cone.slice p).Exact) :
    Function.Surjective (F.onH p) := by
  apply (F.surjective_iff p).mpr
  intro y hy
  obtain ⟨⟨v, u⟩, h⟩ := ex (y, 0) (by
    change (Y.d (p+1) y + F.app ((p+1)+1) 0, -X.d ((p+1)+1) 0) = 0
    simp [hy])
  change (Y.d p v + F.app (p+1) u, -X.d (p+1) u) = (y, 0) at h
  exact ⟨u, v, neg_eq_zero.mp (congrArg Prod.snd h), congrArg Prod.fst h⟩

theorem injective_of_cone_exact (p : ℤ) (ex : (F.cone.slice p).Exact) :
    Function.Injective (F.onH (p+1)) := by
  apply (F.injective_iff (p+1)).mpr
  intro x hx w hw
  obtain ⟨⟨_, u⟩, h⟩ := ex (-w, x) (by
    change (Y.d (p+1) (-w) + F.app ((p+1)+1) x, -X.d ((p+1)+1) x) = 0
    simp [hw, hx])
  exact ⟨-u, by rw [map_neg]; exact congrArg Prod.snd h⟩

theorem bijective_of_two_cones (p : ℤ) (left : (F.cone.slice (p-1)).Exact)
    (right : (F.cone.slice p).Exact) : Function.Bijective (F.onH p) := by
  refine ⟨?_, F.surjective_of_cone_exact p right⟩
  exact (congrArg (fun s => Function.Injective (F.onH s)) (Int.sub_add_cancel p 1)).mp
    (F.injective_of_cone_exact (p-1) left)

end Hom
end System
end
end HigherReconstruction.HHArityCone
