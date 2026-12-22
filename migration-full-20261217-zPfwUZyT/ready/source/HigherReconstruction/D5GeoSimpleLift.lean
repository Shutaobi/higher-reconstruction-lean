import HigherReconstruction.D5GeoSelfExt

/-!
Lift a map S → Q through an arbitrary epimorphism with kernel S.
The failure of a linear lift to commute with the action is a concrete
cocycle; subtract its inner representative to obtain a module map.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
variable {M Q : Type u}
    [AddCommGroup M] [Module F M] [Module B M] [IsScalarTower F B M]
    [AddCommGroup Q] [Module F Q] [Module B Q] [IsScalarTower F B Q]
    (i : S →ₗ[B] M) (p : M →ₗ[B] Q) (u : S →ₗ[B] Q)
    (mono : Function.Injective i) (epi : Function.Surjective p)
    (ex : ∀ m, p m=0 ↔ ∃ x, i x=m)

omit [Module F Q] [IsScalarTower F B Q] in
include mono ex in
theorem defect_cycle (j : S →ₗ[F] M) (hj : ∀ x, p (j x)=u x) :
    ∃ z : cocycles F B S, ∀ a x, i (z.val a x)=defect j a x := by
  obtain ⟨l,hl⟩ := (i.restrictScalars F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr mono)
  let d : B →ₗ[F] S →ₗ[F] S :=
    { toFun := fun a => l.comp (defect j a)
      map_add' := fun a b => by rw [map_add]; exact LinearMap.comp_add _ _ _
      map_smul' := fun c a => by rw [map_smul]; exact LinearMap.ext fun x => map_smul l c _ }
  have g (a : B) (x : S) : i (d a x)=defect j a x := by
    have h : p (defect j a x)=0 := by
      change p (a • j x-j (a • x))=0
      rw [map_sub,map_smul,hj,hj,map_smul,sub_self]
    obtain ⟨y,hy⟩ := (ex _).mp h
    change i (l (defect j a x))=_
    rw [← hy,show l (i y)=y from DFunLike.congr_fun hl y]
  have c : d ∈ cocycles F B S := by
    intro a b x
    apply mono
    rw [map_add,map_smul,g,g,g,defect_law]
  exact ⟨⟨d,c⟩,g⟩

include mono ex epi in
theorem lift_simple [Module.Finite F B] [Module.Finite F S]
    (dim : Module.finrank F (ExtOne F B S)=0) :
    ∃ v : S →ₗ[B] M, ∀ x, p (v x)=u x := by
  obtain ⟨l,hl⟩ := (p.restrictScalars F).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr epi)
  let j := l.comp (u.restrictScalars F)
  have hj (x : S) : p (j x)=u x := DFunLike.congr_fun hl (u x)
  obtain ⟨z,hz⟩ := defect_cycle i p u mono ex j hj
  obtain ⟨w,hw⟩ := inner_of_dim dim z
  let v := j - (i.restrictScalars F).comp w
  have mod (a : B) (x : S) : v (a • x)=a • v x := by
    have h := hz a x
    rw [hw,map_sub,map_smul] at h
    change a • i (w x)-i (w (a • x))=a • j x-j (a • x) at h
    change j (a • x)-i (w (a • x))=a • (j x-i (w x))
    rw [smul_sub]
    calc
      _ = a • j x - a • i (w x) + ((a • i (w x)-i (w (a • x))) -
          (a • j x-j (a • x))) := by abel
      _ = _ := by rw [h,sub_self,add_zero]
  let z' : S →ₗ[B] M := { v.toAddHom with map_smul' := mod }
  refine ⟨z',fun x => ?_⟩
  change p (j x-i (w x))=u x
  rw [map_sub,hj,(ex _).mpr ⟨_,rfl⟩,sub_zero]

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
