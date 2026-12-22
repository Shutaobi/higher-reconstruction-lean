import HigherReconstruction.DiagonalBRTVLiteralBlockCokerMaps31

/-! The genuine exact sequence of the original upper triangular
cokernel when the bottom block is injective, with explicit
coordinate witnesses for all terms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
universe u v
variable {R : Type u} [CommRing R] {A B M N : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (dY : A →ₗ[R] B) (dX : M →ₗ[R] N) (f : M →ₗ[R] B)

theorem incl_injective31 (hX : Function.Injective dX) : Function.Injective (incl31 dY dX f) := by
  have hz (x : B ⧸ LinearMap.range dY) (hx : incl31 dY dX f x=0) : x=0 := by
    obtain ⟨b,rfl⟩ := (LinearMap.range dY).mkQ_surjective x
    change incl31 dY dX f ((LinearMap.range dY).mkQ b)=0 at hx
    rw [incl_mk31] at hx
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    have h₂ : dX a.2=0 := congrArg Prod.snd ha
    have hu : a.2=0 := hX (h₂.trans (map_zero dX).symm)
    have h₁ : dY a.1+f a.2=b := congrArg Prod.fst ha
    rw [hu,map_zero,add_zero] at h₁
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a.1,h₁⟩
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,h,sub_self]

theorem proj_surjective31 : Function.Surjective (proj31 dY dX f) := by
  intro z
  obtain ⟨n,rfl⟩ := (LinearMap.range dX).mkQ_surjective z
  exact ⟨(LinearMap.range (block31 dY dX f)).mkQ (0,n),rfl⟩

theorem proj_incl_zero31 (x : B ⧸ LinearMap.range dY) :
    proj31 dY dX f (incl31 dY dX f x)=0 := by
  obtain ⟨b,rfl⟩ := (LinearMap.range dY).mkQ_surjective x
  rw [incl_mk31,proj_mk31]
  exact map_zero _

theorem middleExact31 (z : (B×N) ⧸ LinearMap.range (block31 dY dX f)) :
    proj31 dY dX f z=0 ↔ ∃ y, incl31 dY dX f y=z := by
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := (LinearMap.range (block31 dY dX f)).mkQ_surjective z
    change proj31 dY dX f ((LinearMap.range (block31 dY dX f)).mkQ w)=0 at h
    rw [proj_mk31] at h
    obtain ⟨c,hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    refine ⟨(LinearMap.range dY).mkQ (w.1-f c),?_⟩
    rw [incl_mk31]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨(0,-c),Prod.ext ?_ ?_⟩
    · change dY 0+f (-c) = (w.1-f c)-w.1
      rw [map_zero,zero_add,map_neg]
      abel
    · change dX (-c) = (0:N)-w.2
      rw [map_neg,hc,zero_sub]
  · rintro ⟨y,rfl⟩
    exact proj_incl_zero31 dY dX f y

#print axioms incl_injective31
#print axioms proj_surjective31
#print axioms proj_incl_zero31
#print axioms middleExact31
end HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
end
