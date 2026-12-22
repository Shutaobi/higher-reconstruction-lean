import HigherReconstruction.DiagonalCohomology

/-! Two precise adjacent vanishing conditions in a degreewise short
exact sequence of native cochains make its first map bijective on the
indicated H group. The elementwise proof uses the same boundary quotient
as the actual singular Yoneda stages. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.CWExactStage31
open DiagonalTower (Cochain Chain)
open DiagonalClasses (H onH onCycles cls cls_eq exacts)
open DiagonalEnriched (boundaries boundary_at)
universe u v
variable {k : Type u} [CommRing k] {X Y Z : Cochain.{u,v} k}

theorem onH_bij_of_exact_and_adjacent_vanish31 (i : Chain X Y) (p : Chain Y Z)
    (hinj : ∀ q, Function.Injective (i.app q)) (hsurj : ∀ q, Function.Surjective (p.app q))
    (hex : ∀ q y, p.app q y = 0 ↔ ∃ x : X.X q, i.app q x = y)
    (m : ℤ)
    (low : ∀ z : Z.X (m+1), Z.d (m+1) z = 0 → ∃ v : Z.X m, Z.d m v = z)
    (high : ∀ z : Z.X ((m+1)+1), Z.d ((m+1)+1) z = 0 →
      ∃ v : Z.X (m+1), Z.d (m+1) v = z) :
    Function.Bijective (onH i ((m+1)+1)) := by
  let q : ℤ := (m+1)+1
  constructor
  · intro a b h
    obtain ⟨a,rfl⟩ := (exacts X q).mkQ_surjective a
    obtain ⟨b,rfl⟩ := (exacts X q).mkQ_surjective b
    have hb : i.app q a.val - i.app q b.val ∈ boundaries Y q :=
      (cls_eq (onCycles i q a) (onCycles i q b)).1 h
    rw [← map_sub] at hb
    obtain ⟨d,hd⟩ := (boundary_at (D:=Y) (n:=m+1) _).1 hb
    have hpi : p.app q (i.app q (a.val-b.val)) = 0 :=
      (hex q _).2 ⟨_,rfl⟩
    have hp : Z.d (m+1) (p.app (m+1) d) = 0 := by
      rw [p.comm, hd]
      exact hpi
    obtain ⟨v,hv⟩ := low _ hp
    obtain ⟨e,he⟩ := hsurj m v
    have hker : p.app (m+1) (d-Y.d m e) = 0 := by
      rw [map_sub, ← p.comm, he, hv, sub_self]
    obtain ⟨w,hw⟩ := (hex (m+1) _).1 hker
    have hi : i.app q (X.d (m+1) w) = i.app q (a.val-b.val) := by
      change i.app ((m+1)+1) (X.d (m+1) w) = i.app q (a.val-b.val)
      rw [← i.comm, hw, map_sub, Y.dd, sub_zero, hd]
    exact (cls_eq a b).2 ((boundary_at (D:=X) (n:=m+1) _).2 ⟨w, hinj q hi⟩)
  · intro c
    obtain ⟨b,rfl⟩ := (exacts Y q).mkQ_surjective c
    have hb : Y.d q b.val = 0 := b.property
    have hp : Z.d q (p.app q b.val) = 0 := by rw [p.comm, hb, map_zero]
    obtain ⟨v,hv⟩ := high _ hp
    obtain ⟨e,he⟩ := hsurj (m+1) v
    have hker : p.app q (b.val-Y.d (m+1) e) = 0 := by
      rw [map_sub]
      change p.app q b.val - p.app ((m+1)+1) (Y.d (m+1) e) = 0
      rw [← p.comm, he, hv, sub_self]
    obtain ⟨a,ha⟩ := (hex q _).1 hker
    have ha0 : X.d q a = 0 := by
      apply hinj (q+1)
      rw [← i.comm, ha, map_sub, hb, Y.dd, sub_self, map_zero]
    refine ⟨cls X q ⟨a,ha0⟩, ?_⟩
    apply (cls_eq (onCycles i q ⟨a,ha0⟩) b).2
    change i.app q a - b.val ∈ boundaries Y q
    rw [ha]
    refine (boundary_at (D:=Y) (n:=m+1) _).2 ⟨-e, ?_⟩
    rw [map_neg]
    abel

#print axioms onH_bij_of_exact_and_adjacent_vanish31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.CWExactStage31
end
