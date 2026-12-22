import HigherReconstruction.PeifferButterflyQuotient
import HigherReconstruction.PeifferButterflyRaw

/-! # The explicit middle algebra, its projections, and the exact sequence -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k A B Λ Γ U V : Type u} [Field k]
  [Ring A] [Ring B] [Ring Λ] [Ring Γ] [Algebra k A] [Algebra k B] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b)
  (f : FixedPhi.FirstIso (minimal p s) (minimal q r))

def core : ProductModulo k (Raw A U V) where
  μ := rawMul p q f
  η := e0
  G := LinearMap.range (graph p q f)
  lunit := raw_unit_left p q f
  runit := raw_unit_right p q f
  left := by
    rintro x _ ⟨m,rfl⟩
    exact ⟨_,(graph_left p q f x m).symm⟩
  right := by
    rintro _ y ⟨m,rfl⟩
    exact ⟨_,(graph_right p q f y m).symm⟩
  assoc x y z := ⟨_,(graph_associator p q f x y z).symm⟩

abbrev Middle := (core p q f).Body
abbrev mk := (core p q f).π

theorem mk_surjective : Function.Surjective (mk p q f) := (core p q f).onto

theorem mk_mul (x y : Raw A U V) :
    mk p q f x * mk p q f y = mk p q f (rawMul p q f x y) := rfl

def evX : Middle p q f →ₐ[k] Λ :=
  (core p q f).lift ((feed s).comp (laneX (k:=k)))
    (by
      rintro _ ⟨m,rfl⟩
      change s.σ 0 + X.bd (ι p m) = 0
      rw [map_zero,kernel_ι,zero_add])
    (section_one s)
    (by
      intro x y
      change feed s (laneX (k:=k) (rawMul p q f x y)) = _
      rw [laneX_mul,feed_pair]
      rfl)

def evY : Middle p q f →ₐ[k] Γ :=
  (core p q f).lift ((feed (corrected p q f)).comp (laneY f.h0))
    (by
      rintro _ ⟨m,rfl⟩
      change r.σ (f.h0 0) + Y.bd (ι q (f.unary.e m)) = 0
      rw [map_zero,map_zero,kernel_ι,zero_add])
    (by
      change r.σ (f.h0 1) + Y.bd 0 = 1
      rw [map_one,r.unital,map_zero,add_zero])
    (by
      intro x y
      change feed (corrected p q f) (laneY f.h0 (rawMul p q f x y)) = _
      rw [laneY_mul,feed_pair]
      rfl)

theorem evX_mk (x : Raw A U V) :
    evX p q f (mk p q f x) = feed s (laneX (k:=k) x) := rfl

theorem evY_mk (x : Raw A U V) :
    evY p q f (mk p q f x) = feed (corrected p q f) (laneY f.h0 x) := rfl

def π : Middle p q f →ₐ[k] A := X.q.comp (evX p q f)

theorem π_mk (x : Raw A U V) : π p q f (mk p q f x) = x.1 :=
  quotient_feed s (laneX (k:=k) x)

theorem overY (x : Middle p q f) : Y.q (evY p q f x) = f.h0 (π p q f x) := by
  obtain ⟨x,rfl⟩ := mk_surjective p q f x
  rw [π_mk,evY_mk,quotient_feed]
  rfl

theorem π_onto : Function.Surjective (π p q f) :=
  fun x => ⟨mk p q f (x,0,0),π_mk p q f (x,0,0)⟩

def δ : U × V →ₗ[k] Middle p q f := (mk p q f).comp inject

theorem δ_mk (u : U × V) : δ p q f u = mk p q f (0,u) := rfl

theorem evX_δ (u : U × V) : evX p q f (δ p q f u) = X.bd u.1 := by
  change s.σ 0 + X.bd u.1 = _
  rw [map_zero,zero_add]

theorem evY_δ (u : U × V) : evY p q f (δ p q f u) = Y.bd u.2 := by
  change r.σ (f.h0 0) + Y.bd u.2 = _
  rw [map_zero,map_zero,zero_add]

theorem π_exact (x : Middle p q f) : π p q f x = 0 ↔ x ∈ LinearMap.range (δ p q f) := by
  constructor
  · obtain ⟨⟨z,u⟩,rfl⟩ := mk_surjective p q f x
    rw [π_mk]
    intro h
    change z = 0 at h
    subst z
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact π_mk p q f (0,u)

theorem δ_zero (u : U × V) :
    δ p q f u = 0 ↔ ∃ m : M, ι p m = u.1 ∧ ι q (f.unary.e m) = u.2 := by
  rw [δ_mk]
  rw [show mk p q f (0,u) = 0 ↔ (0,u) ∈ LinearMap.range (graph p q f) from
    (core p q f).dies _]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,congrArg (fun x => x.2.1) h,congrArg (fun x => x.2.2) h⟩
  · rintro ⟨m,h,g⟩
    exact ⟨m,Prod.ext rfl (Prod.ext h g)⟩

#print axioms core
#print axioms π_exact
#print axioms δ_zero
end HigherReconstruction.PeifferBar.Butterfly

