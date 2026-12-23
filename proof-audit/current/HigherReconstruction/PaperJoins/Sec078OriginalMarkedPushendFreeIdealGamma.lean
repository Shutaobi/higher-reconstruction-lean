import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import HigherReconstruction.PeifferStable
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open scoped ModuleCat.Algebra

variable {R : CommRingCat.{0}} {X : Scheme.{0}} (f : X ⟶ Spec R)

/-- Evaluate on the whole base, with scalars in R itself (not another copy of ΓO). -/
def baseSections78 (R : CommRingCat.{0}) : (Spec R).Modules ⥤ ModuleCat.{0} R :=
  SheafOfModules.evaluation (Spec R).ringCatSheaf (op (⊤ : (Spec R).Opens)) ⋙
    ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom

abbrev sections78 : X.Modules ⥤ ModuleCat.{0} R :=
  nativeSameFActualModuleDirectImageFunctor f ⋙ baseSections78 R

/-- The scalar chart comes from Spec and the very same underived f-sharp. -/
def freeLine78 [IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom] :
    (sections78 f).obj (nativeStructureModule X) ≃ₗ[R] R := by
  let v := Scheme.ΓSpecIso R
  have scalarRead {A B : CommRingCat.{0}} (w : A ≅ B) (r : B) (t : A) :
      w.hom.hom (w.inv.hom r * t) = r * w.hom.hom t :=
    (w.hom.hom.map_mul (w.inv.hom r) t).trans
      (congrArg (fun s : B => s * w.hom.hom t) (CommRingCat.hom_inv_apply w r))
  let b : (baseSections78 R).obj (nativeStructureModule (Spec R)) ≃ₗ[R] R :=
    { toFun := v.hom.hom
      invFun := v.inv.hom
      left_inv := CommRingCat.inv_hom_apply v
      right_inv := CommRingCat.hom_inv_apply v
      map_add' := v.hom.hom.map_add
      map_smul' := fun r t => scalarRead v r t }
  exact (((baseSections78 R).mapIso
    (asIso (nativeActualRelativeStructureUnit f).toDirectImageHom)).toLinearEquiv.symm).trans b

private theorem sec_comp {D E F : X.Modules} (a : D ⟶ E) (b : E ⟶ F)
    (x : (sections78 f).obj D) :
    ((sections78 f).map (a ≫ b)).hom x =
      ((sections78 f).map b).hom (((sections78 f).map a).hom x) := by
  exact congrArg (fun m : (sections78 f).obj D ⟶ (sections78 f).obj F => m.hom x)
    ((sections78 f).map_comp a b)

private theorem sec_zero {D E : X.Modules} (x : (sections78 f).obj D) :
    ((sections78 f).map (0 : D ⟶ E)).hom x = 0 :=
  (nativeSameFActualModuleDirectImageFunctor_map_app f (0 : D ⟶ E) ⊤ x).trans rfl

private theorem sec_add {D E : X.Modules} (a b : D ⟶ E) (x : (sections78 f).obj D) :
    ((sections78 f).map (a + b)).hom x = ((sections78 f).map a).hom x +
      ((sections78 f).map b).hom x := by
  have ha := nativeSameFActualModuleDirectImageFunctor_map_app f a ⊤ x
  have hb := nativeSameFActualModuleDirectImageFunctor_map_app f b ⊤ x
  exact (nativeSameFActualModuleDirectImageFunctor_map_app f (a+b) ⊤ x).trans
    (congrArg₂ (· + ·) ha hb).symm

private theorem sec_id {D : X.Modules} (x : (sections78 f).obj D) :
    ((sections78 f).map (𝟙 D)).hom x = x :=
  congrArg (fun m : (sections78 f).obj D ⟶ (sections78 f).obj D => m.hom x)
    ((sections78 f).map_id D)


private theorem sec_back_id {D E : X.Modules} (a : D ⟶ E) (b : E ⟶ D)
    (h : a ≫ b = 𝟙 D) (x : (sections78 f).obj D) :
    ((sections78 f).map b).hom (((sections78 f).map a).hom x) = x :=
  (sec_comp f a b x).symm.trans (by rw [h]; exact sec_id f x)

private theorem sec_back_zero {D E F : X.Modules} (a : D ⟶ E) (b : E ⟶ F)
    (h : a ≫ b = 0) (x : (sections78 f).obj D) :
    ((sections78 f).map b).hom (((sections78 f).map a).hom x) = 0 :=
  (sec_comp f a b x).symm.trans (by rw [h]; exact sec_zero f x)

section
variable [IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom]
variable {T N : X.Modules}
  (i₀ : nativeStructureModule X ⟶ T) (p₀ : T ⟶ nativeStructureModule X)
  (i₁ : N ⟶ T) (p₁ : T ⟶ N)
  (l₀₀ : i₀ ≫ p₀ = 𝟙 _) (l₁₀ : i₁ ≫ p₀ = 0)
  (l₀₁ : i₀ ≫ p₁ = 0) (l₁₁ : i₁ ≫ p₁ = 𝟙 _)
  (total : p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 T)

include l₀₀ l₁₀ l₀₁ l₁₁ total in
private def split78 : (sections78 f).obj T ≃ₗ[R] (R × (sections78 f).obj N) := by
  let G := sections78 f
  let u := freeLine78 f
  let b := (u.toLinearMap.comp (G.map p₀).hom).prod (G.map p₁).hom
  refine { b with invFun := fun y => (G.map i₀).hom (u.symm y.1) + (G.map i₁).hom y.2,
                  left_inv := ?_, right_inv := ?_ }
  · intro x
    change (G.map i₀).hom (u.symm (u ((G.map p₀).hom x))) +
      (G.map i₁).hom ((G.map p₁).hom x) = x
    rw [u.symm_apply_apply, ← sec_comp f p₀ i₀ x, ← sec_comp f p₁ i₁ x]
    rw [← sec_add f (p₀ ≫ i₀) (p₁ ≫ i₁) x, total]
    exact sec_id f x
  · rintro ⟨r,m⟩
    change (u ((G.map p₀).hom ((G.map i₀).hom (u.symm r) + (G.map i₁).hom m)),
      (G.map p₁).hom ((G.map i₀).hom (u.symm r) + (G.map i₁).hom m)) = (r,m)
    apply Prod.ext
    · change u ((G.map p₀).hom ((G.map i₀).hom (u.symm r) + (G.map i₁).hom m)) = r
      calc
        _ = u ((G.map p₀).hom ((G.map i₀).hom (u.symm r)) +
               (G.map p₀).hom ((G.map i₁).hom m)) :=
          congrArg (fun a => u a) ((G.map p₀).hom.map_add _ _)
        _ = u (u.symm r + 0) := congrArg (fun a => u a) (congrArg₂ (· + ·)
          (sec_back_id f i₀ p₀ l₀₀ (u.symm r)) (sec_back_zero f i₁ p₀ l₁₀ m))
        _ = r := (congrArg (fun a => u a) (add_zero (u.symm r))).trans (u.apply_symm_apply r)
    · change (G.map p₁).hom ((G.map i₀).hom (u.symm r) + (G.map i₁).hom m) = m
      calc
        _ = (G.map p₁).hom ((G.map i₀).hom (u.symm r)) +
            (G.map p₁).hom ((G.map i₁).hom m) := (G.map p₁).hom.map_add _ _
        _ = 0 + m := congrArg₂ (· + ·)
          (sec_back_zero f i₀ p₁ l₀₁ (u.symm r)) (sec_back_id f i₁ p₁ l₁₁ m)
        _ = m := zero_add _

/-- All two-sided products are included: Ideal.span by itself would generate only a left ideal. -/
def originalFactorIdeal78 {S : Type*} [Ring S] (e : S) : Ideal S :=
  Ideal.span (Set.range (fun xy : S × S => xy.1 * e * xy.2))

private theorem ker_of_quotient78 {k S B : Type} [Field k] [Ring S] [Ring B]
    [Algebra k S] [Algebra k B] (q : S →ₐ[k] B) (e : S)
    (h : BalancedModel.QuotientBy q e) : RingHom.ker q.toRingHom = originalFactorIdeal78 e := by
  apply le_antisymm
  · intro z hz
    exact h.sums (fun x => x ∈ originalFactorIdeal78 e) (Ideal.zero_mem _)
      (fun x y => Ideal.subset_span ⟨(x,y),rfl⟩)
      (fun _ _ hu hv => Ideal.add_mem _ hu hv) z hz
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change q (x * e * y) = 0
    rw [map_mul, map_mul, h.kills, mul_zero, zero_mul]

variable {k : Type} [Field k] [Algebra k R] [Algebra k (CategoryTheory.End T)]

include l₀₀ l₁₀ l₀₁ l₁₁ total in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1200000 in
/-- Original contraction algebra -> stable End_R(Γ(f_*N)), with its value on every
representative. V and Vnat are precisely the natural full End comparison of VdB,
not an equivalence of quotients. The other inputs are the original sheaf splitting
and the ordinary f-sharp isomorphism; no derived-adjunction or AR inputs. -/
theorem originalMarkedContraction78
    (V : CategoryTheory.End T ≃ₐ[k] Module.End R ((sections78 f).obj T))
    (Vnat : ∀ z : CategoryTheory.End T, V z = ((sections78 f).map z.asHom).hom) :
    let e := CategoryTheory.End.of (p₀ ≫ i₀)
    let J := originalFactorIdeal78 e
    ∃ E : CategoryTheory.End T ≃ₐ[k] Module.End R (R × (sections78 f).obj N),
      E e = (C R ((sections78 f).obj N)).e ∧
      ∃ h : J.IsTwoSided,
        letI : J.IsTwoSided := h
        letI : Semiring (CategoryTheory.End T ⧸ J) := (Ideal.Quotient.ring J).toSemiring
        ∃ γ : (CategoryTheory.End T ⧸ J) ≃ₐ[k] Stable R ((sections78 f).obj N),
          ∀ z : CategoryTheory.End T, γ (Ideal.Quotient.mk J z) =
            Ideal.Quotient.mk (freeIdeal R ((sections78 f).obj N))
              (((sections78 f).map p₁).hom.comp
                (((sections78 f).map z.asHom).hom.comp ((sections78 f).map i₁).hom)) := by
  let G := sections78 f
  let u := freeLine78 f
  let e := CategoryTheory.End.of (p₀ ≫ i₀)
  let C₀ := C R (G.obj N)
  let s : G.obj T ≃ₗ[R] (R × G.obj N) :=
    split78 (f := f) (i₀ := i₀) (p₀ := p₀) (i₁ := i₁) (p₁ := p₁)
      (total := total) (l₀₀ := l₀₀) (l₁₀ := l₁₀) (l₀₁ := l₀₁) (l₁₁ := l₁₁)
  let c : Module.End R (G.obj T) ≃ₐ[k] Module.End R (R × G.obj N) :=
    { __ := s.conjRingEquiv
      commutes' := fun a => by
        apply LinearMap.ext
        intro x
        change (s.restrictScalars k) (a • (s.symm x)) = a • x
        exact ((s.restrictScalars k).map_smul a (s.symm x)).trans
          (congrArg (fun v : R × G.obj N => a • v) (s.apply_symm_apply x)) }
  let E := V.trans c
  have mark : E e = C₀.e := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := s.surjective y
    change s (V e (s.symm (s x))) = ((s x).1,0)
    rw [s.symm_apply_apply, Vnat]
    change (u ((G.map p₀).hom ((G.map (p₀ ≫ i₀)).hom x)),
      (G.map p₁).hom ((G.map (p₀ ≫ i₀)).hom x)) = (u ((G.map p₀).hom x),0)
    let t := (G.map p₀).hom x
    calc
      _ = (u ((G.map p₀).hom ((G.map i₀).hom t)), (G.map p₁).hom ((G.map i₀).hom t)) :=
        congrArg (fun a : G.obj T => (u ((G.map p₀).hom a), (G.map p₁).hom a))
          (sec_comp f p₀ i₀ x)
      _ = _ := congrArg₂ Prod.mk
        (congrArg (fun a => u a) (sec_back_id f i₀ p₀ l₀₀ t)) (sec_back_zero f i₀ p₁ l₀₁ t)
  have ei : E.symm C₀.e = e := by rw [← mark, E.symm_apply_apply]
  let j := (actual (T := R) (M := G.obj N) k).symm
  let q := j.toAlgHom.comp ((C₀.read k).comp E.toAlgHom)
  let h := C₀.laws k
  have laws : BalancedModel.QuotientBy q e := by
    constructor
    · apply E.injective
      rw [map_mul, mark, h.idem]
    · change j (C₀.read k (E e)) = 0
      rw [mark, h.kills, map_zero]
    · exact j.surjective.comp (h.onto.comp E.surjective)
    · intro P pz ps pa z hz
      have hz' : C₀.read k (E z) = 0 :=
        j.injective (hz.trans j.map_zero.symm)
      have w := h.sums (fun x => P (E.symm x)) (by simpa only [map_zero] using pz)
        (fun x y => by simpa only [map_mul, ei] using ps (E.symm x) (E.symm y))
        (fun x y hx hy => by simpa only [map_add] using pa (E.symm x) (E.symm y) hx hy)
        (E z) hz'
      simpa only [AlgEquiv.symm_apply_apply] using w
  have hj := ker_of_quotient78 q e laws
  letI htwo : (originalFactorIdeal78 e).IsTwoSided := hj ▸ inferInstanceAs (RingHom.ker q.toRingHom).IsTwoSided
  letI : Semiring (CategoryTheory.End T ⧸ originalFactorIdeal78 e) :=
    (Ideal.Quotient.ring (originalFactorIdeal78 e)).toSemiring
  let γ := (Ideal.quotientEquivAlgOfEq k hj.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := q) laws.onto)
  refine ⟨E, mark, htwo, γ, ?_⟩
  intro z
  change j (C₀.read k (E z)) = _
  calc
    _ = Ideal.Quotient.mk (freeIdeal R (G.obj N)) (clip (E z)) := by apply actual_inv
    _ = _ := by
      apply congrArg (Ideal.Quotient.mk (freeIdeal R (G.obj N)))
      apply LinearMap.ext
      intro x
      change (G.map p₁).hom (V z ((G.map i₀).hom (u.symm 0) + (G.map i₁).hom x)) =
        (G.map p₁).hom ((G.map z.asHom).hom ((G.map i₁).hom x))
      rw [Vnat, map_zero, map_zero, zero_add]

end
#print axioms freeLine78
#print axioms originalMarkedContraction78
end HigherReconstruction.D5ActualAffine.OriginalCurveMark
end
