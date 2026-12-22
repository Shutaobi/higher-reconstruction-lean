import HigherReconstruction.DiagonalEnrichedExternal

/-! # Vanishing and the actual cone criterion -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}


def Acyclic (C : Cochain.{u,v} Λ) : Prop :=
  ∀ n (x : C.X (n+1)), C.d (n+1) x = 0 → ∃ y, C.d n y = x

theorem acyclic_cone (f : Chain D E) (h : Quasi f) : Acyclic (mappingCone f) := by
  intro n z hz
  have hx : E.d (n+1) z.1 + f.app (n+1+1) z.2 = 0 := congrArg Prod.fst hz
  have hy : -D.d (n+1+1) z.2 = 0 := congrArg Prod.snd hz
  obtain ⟨v,hv⟩ := h.detect (n+1) z.2 (neg_eq_zero.mp hy)
    ⟨-z.1,by rw [map_neg];exact (eq_neg_of_add_eq_zero_right hx).symm⟩
  obtain ⟨x,hx',w,hw⟩ := h.lift n (z.1 + f.app (n+1) v) (by rw [map_add,f.comm,hv,hx])
  refine ⟨(w,x-v),Prod.ext ?_ ?_⟩
  · change E.d n w + f.app (n+1) (x-v) = z.1
    rw [map_sub,← add_sub_assoc,add_comm (E.d n w),hw,add_sub_cancel_right]
  · change -D.d (n+1) (x-v) = z.2
    rw [map_sub,hx',hv,zero_sub,neg_neg]

theorem quasi_of_acyclic (f : Chain D E) (h : Acyclic (mappingCone f)) : Quasi f := by
  constructor
  · intro n y hy
    obtain ⟨z,hz⟩ := h n (y,0) (Prod.ext
      (by change E.d (n+1) y + f.app (n+1+1) 0 = 0;rw [hy,map_zero,zero_add])
      (by change -D.d (n+1+1) 0 = 0;rw [map_zero,neg_zero]))
    exact ⟨z.2,neg_eq_zero.mp (congrArg Prod.snd hz),z.1,
      (add_comm _ _).trans (congrArg Prod.fst hz)⟩
  · intro n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
    rintro x hx ⟨w,hw⟩
    obtain ⟨z,hz⟩ := h m (w,-x) (Prod.ext
      (by change E.d (m+1) w + f.app (m+1+1) (-x) = 0;rw [hw,map_neg,add_neg_cancel])
      (by change -D.d (m+1+1) (-x) = 0;rw [map_neg,hx,neg_zero,neg_zero]))
    exact ⟨z.2,neg_injective (congrArg Prod.snd hz)⟩

theorem acyclic_iff_cone (f : Chain D E) : Acyclic (mappingCone f) ↔ Quasi f :=
  ⟨quasi_of_acyclic f,acyclic_cone f⟩

theorem Acyclic.of_quasi (h : Acyclic C) (f : Chain C D) (hf : Quasi f) : Acyclic D := by
  intro n y hy
  obtain ⟨x,hx,w,rfl⟩ := hf.lift n y hy
  obtain ⟨z,rfl⟩ := h n x hx
  exact ⟨f.app n z + w,by rw [map_add,f.comm]⟩

theorem Acyclic.pull (h : Acyclic D) (f : Chain C D) (hf : Quasi f) : Acyclic C := by
  intro n x hx
  exact hf.detect n x hx (h n _ (by rw [f.comm,hx,map_zero]))

#print axioms acyclic_iff_cone
#print axioms Acyclic.of_quasi
#print axioms Acyclic.pull
end
end HigherReconstruction.DiagonalEnriched
