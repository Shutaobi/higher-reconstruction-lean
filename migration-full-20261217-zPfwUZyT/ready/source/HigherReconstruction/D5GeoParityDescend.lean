import HigherReconstruction.D5GeoParityComplex

/-!
A chain map induces a unique linear map on any two presentations of
cohomology. No choice of splitting can affect that map.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Parity
universe u
variable {K : Type u} [Field K] {C C' : Complex K} {H H' : Type u}
    [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
    (p : Morph C C') (A : Classes C H) (B : Classes C' H')

theorem Morph.compatible {x y : C.Z} (h : A.q x=A.q y) :
    B.q (p.cycles x)=B.q (p.cycles y) := by
  obtain ⟨v,hv⟩ := (A.eq _ _).mp h
  apply (B.eq _ _).mpr
  exact ⟨p.g v,by rw [p.e,hv,map_sub,p.cycles_apply,p.cycles_apply]⟩

theorem Morph.induced : ∃! f : H →ₗ[K] H', Induces p A B f := by
  obtain ⟨j,hj⟩ := A.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr A.onto)
  let f := B.q.comp (p.cycles.comp j)
  have h : Induces p A B f := by
    intro x
    exact p.compatible A B (DFunLike.congr_fun hj (A.q x)).symm
  refine ⟨f,h,?_⟩
  intro g hg
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := A.onto y
  exact (hg x).symm.trans (h x)

def Morph.descend : H →ₗ[K] H' := Classical.choose (p.induced A B).exists

theorem Morph.descend_apply (x : C.Z) :
    p.descend A B (A.q x)=B.q (p.cycles x) :=
  (Classical.choose_spec (p.induced A B).exists x).symm

end Parity
end HigherReconstruction.D5Contact.Formal.Geometry
