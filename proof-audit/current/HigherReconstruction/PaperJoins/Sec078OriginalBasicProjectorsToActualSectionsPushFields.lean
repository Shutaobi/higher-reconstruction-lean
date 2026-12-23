import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma
import HigherReconstruction.JFOrder

/- The two VdB basic-summand facts are stated inside End_X(T), before taking
sections or a stable quotient.  No rank of ΓN and no module of rank one is assumed.
The target is exactly the indecomp/nonfree pair required by OneCurve.Push. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open scoped ModuleCat.Algebra

variable {k : Type} [Field k] {R : CommRingCat.{0}} [Nontrivial R] [Algebra k R]
  {X : Scheme.{0}} (f : X ⟶ Spec R)
  [IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom]
  {T N : X.Modules} [Algebra k (CategoryTheory.End T)]
  (i₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
  (i₁ : N ⟶ T) (p₁ : T ⟶ N)
  (aa : i₀ ≫ p₀ = 𝟙 _) (ba : i₁ ≫ p₀ = 0)
  (ab : i₀ ≫ p₁ = 0) (bb : i₁ ≫ p₁ = 𝟙 _)
  (tot : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 T)
  (V : CategoryTheory.End T ≃ₐ[k] Module.End R ((sections78 f).obj T))
  (Vnat : ∀ z : CategoryTheory.End T, V z = ((sections78 f).map z.asHom).hom)

include aa ba ab bb tot V Vnat in
set_option maxHeartbeats 1800000 in
theorem originalBasicSectionsFields78
    (active : CategoryTheory.End.of (p₁ ≫ i₁) ≠ 0)
    (primitive : ∀ v : CategoryTheory.End T, v*v=v →
      CategoryTheory.End.of (p₁ ≫ i₁) * v = v →
      v * CategoryTheory.End.of (p₁ ≫ i₁) = v →
      v = 0 ∨ v = CategoryTheory.End.of (p₁ ≫ i₁))
    (distinct : ¬ ∃ x y : CategoryTheory.End T,
      y*x = CategoryTheory.End.of (p₀ ≫ i₀) ∧ x*y = CategoryTheory.End.of (p₁ ≫ i₁)) :
    ResidueDual.Node.Indecomp R ((sections78 f).obj N) ∧
      ¬ Module.Free R ((sections78 f).obj N) := by
  classical
  let M := (sections78 f).obj N
  let e₀ := CategoryTheory.End.of (p₀ ≫ i₀)
  let e₁ := CategoryTheory.End.of (p₁ ≫ i₁)
  obtain ⟨E,hm,_⟩ :=
    originalMarkedContraction78 (k := k) f i₀ p₀ i₁ p₁ aa ba ab bb tot V Vnat
  change E e₀ = (C R M).e at hm
  have sum : e₀ + e₁ = 1 := congrArg CategoryTheory.End.of tot
  have back : e₁ = 1-e₀ := eq_sub_iff_add_eq.mpr ((add_comm e₁ e₀).trans sum)
  have hn : E e₁ = push (1 : Module.End R M) := by
    rw [back, map_sub, map_one, hm]
    apply LinearMap.ext
    rintro ⟨r,m⟩
    change (r - r, m - 0) = (0,m)
    rw [sub_self, sub_zero]
  haveI : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with hs | ht
    · exfalso
      apply active
      change e₁ = 0
      apply E.injective
      rw [map_zero, hn]
      apply LinearMap.ext
      rintro ⟨r,m⟩
      change ((0 : R),m) = (0,0)
      exact congrArg (fun t : M => ((0 : R),t)) (@Subsingleton.elim M hs m 0)
    · exact ht
  have idem (b : Module.End R M) (bb' : b*b=b) : b=0 ∨ b=1 := by
    let v := E.symm (push b)
    have hv : E v = push b := E.apply_symm_apply _
    have vv : v*v=v := by
      apply E.injective
      rw [map_mul, hv]
      apply LinearMap.ext
      intro t
      change ((0:R),b (b t.2)) = (0,b t.2)
      exact congrArg (fun w : M => ((0:R),w)) (DFunLike.congr_fun bb' t.2)
    have l : e₁*v=v := by
      apply E.injective
      rw [map_mul, hn, hv]
      apply LinearMap.ext
      rintro ⟨r,m⟩
      rfl
    have r : v*e₁=v := by
      apply E.injective
      rw [map_mul, hn, hv]
      apply LinearMap.ext
      rintro ⟨r,m⟩
      rfl
    rcases primitive v vv l r with hz | ho
    · left
      have h : push b = 0 := hv.symm.trans ((congrArg E hz).trans E.map_zero)
      apply LinearMap.ext
      intro m
      exact congrArg Prod.snd (DFunLike.congr_fun h ((0:R),m))
    · right
      have h : push b = push (1 : Module.End R M) :=
        hv.symm.trans ((congrArg E ho).trans hn)
      apply LinearMap.ext
      intro m
      exact congrArg Prod.snd (DFunLike.congr_fun h ((0:R),m))
  refine ⟨ResidueDual.Node.indecomp_of_idem (R := R) (X := M) idem, ?_⟩
  intro hfree
  letI : Module.Free R M := hfree
  let B := Module.Free.chooseBasis R M
  let j := Classical.choice (inferInstance : Nonempty (Module.Free.ChooseBasisIndex R M))
  let c : Corner R M :=
    { p := B.coord j
      j := LinearMap.toSpanSingleton R M (B j)
      split := by
        intro r
        change B.coord j (r • B j) = r
        rw [map_smul]
        change r * B.repr (B j) j = r
        simp }
  rcases idem c.e c.e_idem with hz | ho
  · have one : c.p (c.e (c.j 1)) = (1:R) := by
      change c.p (c.j (c.p (c.j 1))) = 1
      rw [c.split, c.split]
    rw [hz, LinearMap.zero_apply, map_zero] at one
    exact zero_ne_one one
  · let x : Module.End R (R × M) :=
      (LinearMap.inr R R M).comp (c.j.comp (LinearMap.fst R R M))
    let y : Module.End R (R × M) :=
      (LinearMap.inl R R M).comp (c.p.comp (LinearMap.snd R R M))
    apply distinct
    refine ⟨E.symm x,E.symm y,?_,?_⟩
    · apply E.injective
      rw [map_mul, E.apply_symm_apply, E.apply_symm_apply, hm]
      apply LinearMap.ext
      rintro ⟨r,m⟩
      change (c.p (c.j r),(0:M)) = (r,0)
      rw [c.split]
    · apply E.injective
      rw [map_mul, E.apply_symm_apply, E.apply_symm_apply, hn]
      apply LinearMap.ext
      rintro ⟨r,m⟩
      change ((0:R), c.j (c.p m)) = (0,m)
      exact congrArg (fun w : M => ((0:R),w)) (DFunLike.congr_fun ho m)

#print axioms originalBasicSectionsFields78

end HigherReconstruction.D5ActualAffine.OriginalCurveMark
