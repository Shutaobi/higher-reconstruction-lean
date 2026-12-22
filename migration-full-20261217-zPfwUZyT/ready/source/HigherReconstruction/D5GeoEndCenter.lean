import HigherReconstruction.D5GeoMatrixSpaces

/-!
The centre of a corner in End(V) is scalar. Use a single nonzero
fixed vector and the restricted rank-one operators rather than
assuming a theorem about centers after localization.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
namespace EndSpace
open Moment.MOV Odd
universe u
variable {F M N : Type u} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (e : Module.End F M)

theorem functional (v : M) (ne : v ≠ 0) : ∃ l : M →ₗ[F] F, l v=1 := by
  let b := Module.Free.chooseBasis F M
  have pos : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h
    exact ne (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i,hi⟩ := pos
  exact ⟨(b.repr v i)⁻¹ • b.coord i,inv_mul_cancel₀ hi⟩

theorem central (idem : e*e=e) (d : Module.End F M) (h : CentralCorner e d) :
    ∃ c : F, d=c • e := by
  by_cases he : e=0
  · subst e
    exact ⟨0,h.1.1.symm.trans (by rw [zero_mul,zero_smul])⟩
  have pos : ∃ x, e x ≠ 0 := by
    by_contra! h'
    exact he (LinearMap.ext h')
  obtain ⟨x,hx⟩ := pos
  obtain ⟨l,hl⟩ := functional (F:=F) (e x) hx
  refine ⟨l (d x),?_⟩
  apply LinearMap.ext
  intro y
  let T := (LinearMap.toSpanSingleton F M y).comp l
  have supp : Supported e (e*T*e) :=
    ⟨by rw [← mul_assoc,← mul_assoc,idem],by rw [mul_assoc _ e e,idem]⟩
  have a : d (e y)=d y := DFunLike.congr_fun h.1.2 y
  have b : e (d x)=d x := DFunLike.congr_fun h.1.1 x
  have q := DFunLike.congr_fun (h.2 _ supp) x
  change d (e (l (e x) • y))=e (l (e (d x)) • y) at q
  rw [hl,one_smul,a,b,map_smul] at q
  exact q

end EndSpace

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
