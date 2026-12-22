import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace HigherReconstruction.OriginalSyzygyQuotientPC
open scoped TensorProduct BigOperators
universe u
variable (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X]

section Evaluation
variable (Y : Type u) [AddCommGroup Y] [Module R Y]

private def rk (y : Y) (φ : X →ₗ[R] R) : X →ₗ[R] Y where
  toFun x := φ x • y
  map_add' x x' := by rw [map_add, add_smul]
  map_smul' c x := by
    rw [map_smul]
    exact mul_smul c (φ x) y

private def form : Y →ₗ[R] (X →ₗ[R] R) →ₗ[R] (X →ₗ[R] Y) :=
  LinearMap.mk₂ R (rk R X Y)
    (fun y z φ => LinearMap.ext (fun x => smul_add (φ x) y z))
    (fun c y φ => LinearMap.ext (fun x => smul_comm (φ x) c y))
    (fun y φ ψ => LinearMap.ext (fun x => add_smul (φ x) (ψ x) y))
    (fun c y φ => LinearMap.ext (fun x => mul_smul c (φ x) y))

def E : Y ⊗[R] (X →ₗ[R] R) →ₗ[R] (X →ₗ[R] Y) :=
  TensorProduct.lift (form R X Y)

theorem E_tmul (y : Y) (φ : X →ₗ[R] R) (x : X) : E R X Y (y ⊗ₜ[R] φ) x = φ x • y := by
  rw [E, TensorProduct.lift.tmul]
  rfl

end Evaluation
variable {Y Z : Type u} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

def post (a : Y →ₗ[R] Z) : (X →ₗ[R] Y) →ₗ[R] (X →ₗ[R] Z) where
  toFun g := a.comp g
  map_add' f g := LinearMap.ext (fun x => map_add a (f x) (g x))
  map_smul' c f := LinearMap.ext (fun x => map_smul a c (f x))

theorem E_left (a : Y →ₗ[R] Z) (t : Y ⊗[R] (X →ₗ[R] R)) :
    E R X Z ((a.rTensor (X →ₗ[R] R)) t) = a.comp (E R X Y t) := by
  change E R X Z ((a.rTensor (X →ₗ[R] R)) t) = post R X a (E R X Y t)
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro y φ
    apply LinearMap.ext
    intro x
    change E R X Z ((a.rTensor (X →ₗ[R] R)) (y ⊗ₜ[R] φ)) x = a (E R X Y (y ⊗ₜ[R] φ) x)
    rw [LinearMap.rTensor_tmul, E_tmul, E_tmul]
    exact (map_smul a _ _).symm
  · intro t t' h h'
    simp only [map_add, h, h']

section FiniteTarget
variable {P ι : Type u} [AddCommGroup P] [Module R P] [Fintype ι]
variable (B : Module.Basis ι R P)

def toTensor : (X →ₗ[R] P) →ₗ[R] P ⊗[R] (X →ₗ[R] R) :=
  ∑ j, ((TensorProduct.mk R P (X →ₗ[R] R)) (B j)).comp (post R X (B.coord j))

theorem toTensor_apply (f : X →ₗ[R] P) :
    toTensor R X B f = ∑ j, B j ⊗ₜ[R] (B.coord j).comp f := by
  simp only [toTensor, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply, post]
  rfl

theorem E_toTensor (f : X →ₗ[R] P) : E R X P (toTensor R X B f) = f := by
  apply LinearMap.ext
  intro x
  rw [toTensor_apply, map_sum, LinearMap.sum_apply]
  simp only [E_tmul, LinearMap.comp_apply, Module.Basis.coord_apply]
  exact B.sum_repr (f x)

theorem toTensor_E (t : P ⊗[R] (X →ₗ[R] R)) : toTensor R X B (E R X P t) = t := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro v φ
    rw [toTensor_apply]
    calc
      _ = ∑ j, ((B.coord j v) • B j) ⊗ₜ[R] φ := by
        apply Finset.sum_congr rfl
        intro j _
        have h : (B.coord j).comp (E R X P (v ⊗ₜ[R] φ)) = (B.coord j v) • φ := by
          apply LinearMap.ext
          intro x
          change B.coord j (E R X P (v ⊗ₜ[R] φ) x) = (B.coord j v) * (φ x)
          rw [E_tmul, map_smul]
          exact mul_comm _ _
        rw [h]
        exact (TensorProduct.smul_tmul (R := R) (B.coord j v) (B j) φ).symm
      _ = (∑ j, B.coord j v • B j) ⊗ₜ[R] φ := (TensorProduct.sum_tmul _ _ _).symm
      _ = v ⊗ₜ[R] φ := congrArg (fun w : P => w ⊗ₜ[R] φ) (B.sum_repr v)
  · intro t t' h h'
    simp only [map_add, h, h']

section Cover
variable (p : P →ₗ[R] Y)

def psi : (X →ₗ[R] LinearMap.ker p) →ₗ[R] LinearMap.ker (E R X Y) :=
  (((p.rTensor (X →ₗ[R] R)).comp (toTensor R X B)).comp
    (post R X (LinearMap.ker p).subtype)).codRestrict (LinearMap.ker (E R X Y)) (by
      intro g
      change E R X Y ((p.rTensor (X →ₗ[R] R)) (toTensor R X B ((LinearMap.ker p).subtype.comp g))) = 0
      rw [E_left, E_toTensor]
      apply LinearMap.ext
      intro x
      exact (g x).property)

theorem psi_onto (hp : Function.Surjective p) : Function.Surjective (psi R X B p) := by
  intro t
  obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective (X →ₗ[R] R) hp t.val
  let g : X →ₗ[R] LinearMap.ker p :=
    (E R X P y).codRestrict (LinearMap.ker p) (by
      intro x
      change p (E R X P y x) = 0
      have h : p.comp (E R X P y) = 0 := by
        rw [← E_left, hy]
        exact t.property
      exact LinearMap.congr_fun h x)
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change (p.rTensor (X →ₗ[R] R)) (toTensor R X B ((LinearMap.ker p).subtype.comp g)) = t.val
  have hg : (LinearMap.ker p).subtype.comp g = E R X P y := LinearMap.ext (fun _ => rfl)
  rw [hg, toTensor_E, hy]

private theorem cover_exact : Function.Exact (LinearMap.ker p).subtype p := by
  intro y
  constructor
  · intro h
    exact ⟨⟨y, h⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    exact v.property

theorem psi_zero_iff (hp : Function.Surjective p) (g : X →ₗ[R] LinearMap.ker p) :
    psi R X B p g = 0 ↔ g ∈ LinearMap.range (E R X (LinearMap.ker p)) := by
  let i := (LinearMap.ker p).subtype
  let iT := i.rTensor (X →ₗ[R] R)
  let pT := p.rTensor (X →ₗ[R] R)
  have ex : Function.Exact iT pT := _root_.rTensor_exact (X →ₗ[R] R) (cover_exact R p) hp
  constructor
  · intro h
    let y := toTensor R X B (i.comp g)
    have hy : pT y = 0 := congrArg Subtype.val h
    obtain ⟨l, hl⟩ := (ex y).mp hy
    refine ⟨l, ?_⟩
    have hg : i.comp (E R X (LinearMap.ker p) l) = i.comp g :=
      (E_left R X i l).symm.trans ((congrArg (E R X P) hl).trans (E_toTensor R X B (i.comp g)))
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun hg x
  · rintro ⟨l, rfl⟩
    apply Subtype.ext
    change pT (toTensor R X B (i.comp (E R X (LinearMap.ker p) l))) = 0
    rw [← E_left, toTensor_E]
    exact (ex (iT l)).mpr ⟨l, rfl⟩

def stableHom (X' K : Type u) [AddCommGroup X'] [Module R X'] [AddCommGroup K] [Module R K] :=
  (X' →ₗ[R] K) ⧸ LinearMap.range (E R X' K)

def stableEquiv (hp : Function.Surjective p) :
    ((X →ₗ[R] LinearMap.ker p) ⧸ LinearMap.range (E R X (LinearMap.ker p))) ≃ₗ[R]
      LinearMap.ker (E R X Y) := by
  let U := LinearMap.range (E R X (LinearMap.ker p))
  let Φ : ((X →ₗ[R] LinearMap.ker p) ⧸ U) →ₗ[R] LinearMap.ker (E R X Y) :=
    U.liftQ (psi R X B p) (by
      intro g hg
      exact (psi_zero_iff R X B p hp g).mpr hg)
  apply LinearEquiv.ofBijective Φ
  constructor
  · intro x y h
    obtain ⟨g, rfl⟩ := U.mkQ_surjective x
    obtain ⟨f, rfl⟩ := U.mkQ_surjective y
    apply (Submodule.Quotient.eq U).mpr
    change psi R X B p g = psi R X B p f at h
    apply (psi_zero_iff R X B p hp (g - f)).mp
    rw [map_sub, h, sub_self]
  · intro t
    obtain ⟨f, hf⟩ := psi_onto R X B p hp t
    exact ⟨U.mkQ f, hf⟩

end Cover
end FiniteTarget

section FiniteFreeFactors
variable (Y : Type u) [AddCommGroup Y] [Module R Y]

def FactorsFiniteFree (f : X →ₗ[R] Y) : Prop :=
  ∃ ι : Type u, Finite ι ∧ ∃ (i : X →ₗ[R] (ι → R)) (o : (ι → R) →ₗ[R] Y), o.comp i = f

private def leftCoords {I J : Type u} : ((I ⊕ J) → R) →ₗ[R] (I → R) :=
  LinearMap.pi (fun i => LinearMap.proj (Sum.inl i : I ⊕ J))

private def rightCoords {I J : Type u} : ((I ⊕ J) → R) →ₗ[R] (J → R) :=
  LinearMap.pi (fun j => LinearMap.proj (Sum.inr j : I ⊕ J))

private def joinCoords {I J : Type u} (f : X →ₗ[R] (I → R)) (g : X →ₗ[R] (J → R)) :
    X →ₗ[R] ((I ⊕ J) → R) :=
  LinearMap.pi (fun ij => Sum.elim (fun i => (LinearMap.proj i).comp f)
    (fun j => (LinearMap.proj j).comp g) ij)

private theorem factor_add {f g : X →ₗ[R] Y}
    (hf : FactorsFiniteFree R X Y f) (hg : FactorsFiniteFree R X Y g) :
    FactorsFiniteFree R X Y (f + g) := by
  obtain ⟨I, hI, fi, fo, rfl⟩ := hf
  obtain ⟨J, hJ, gi, go, rfl⟩ := hg
  letI : Finite I := hI
  letI : Finite J := hJ
  letI : Fintype I := Fintype.ofFinite I
  letI : Fintype J := Fintype.ofFinite J
  refine ⟨I ⊕ J, inferInstance, joinCoords R X fi gi,
    fo.comp (leftCoords R) + go.comp (rightCoords R), ?_⟩
  apply LinearMap.ext
  intro x
  rfl

theorem range_iff_factors (f : X →ₗ[R] Y) :
    f ∈ LinearMap.range (E R X Y) ↔ FactorsFiniteFree R X Y f := by
  constructor
  · rintro ⟨t, rfl⟩
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero]
      refine ⟨PUnit.{u+1}, inferInstance, 0, 0, ?_⟩
      apply LinearMap.ext
      intro x
      rfl
    · intro y φ
      let fi : X →ₗ[R] (PUnit.{u+1} → R) := LinearMap.pi (fun _ => φ)
      let fo : (PUnit.{u+1} → R) →ₗ[R] Y :=
        rk R (PUnit.{u+1} → R) Y y (LinearMap.proj PUnit.unit)
      refine ⟨PUnit.{u+1}, inferInstance, fi, fo, ?_⟩
      apply LinearMap.ext
      intro x
      exact (E_tmul R X Y y φ x).symm
    · intro t t' h h'
      rw [map_add]
      exact factor_add R X Y h h'
  · rintro ⟨I, hI, fi, fo, rfl⟩
    classical
    letI : Finite I := hI
    letI : Fintype I := Fintype.ofFinite I
    let basisI : Module.Basis I R (I → R) := Module.Basis.ofEquivFun (LinearEquiv.refl R (I → R))
    let y := toTensor R X basisI fi
    refine ⟨(fo.rTensor (X →ₗ[R] R)) y, ?_⟩
    change E R X Y ((fo.rTensor (X →ₗ[R] R)) (toTensor R X basisI fi)) = fo.comp fi
    rw [E_left, E_toTensor]

end FiniteFreeFactors
#print axioms range_iff_factors

section Variance
variable {X' : Type u} [AddCommGroup X'] [Module R X']

def pre (b : X' →ₗ[R] X) : (X →ₗ[R] R) →ₗ[R] (X' →ₗ[R] R) where
  toFun φ := φ.comp b
  map_add' _ _ := LinearMap.ext (fun _ => rfl)
  map_smul' _ _ := LinearMap.ext (fun _ => rfl)

def both (a : Y →ₗ[R] Z) (b : X' →ₗ[R] X) : (X →ₗ[R] Y) →ₗ[R] (X' →ₗ[R] Z) where
  toFun g := (a.comp g).comp b
  map_add' g h := LinearMap.ext (fun x => map_add a (g (b x)) (h (b x)))
  map_smul' c g := LinearMap.ext (fun x => map_smul a c (g (b x)))

theorem E_natural (a : Y →ₗ[R] Z) (b : X' →ₗ[R] X) (t : Y ⊗[R] (X →ₗ[R] R)) :
    E R X' Z (TensorProduct.map a (pre R X b) t) = (a.comp (E R X Y t)).comp b := by
  change E R X' Z (TensorProduct.map a (pre R X b) t) = both R X a b (E R X Y t)
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro v φ
    apply LinearMap.ext
    intro x
    change E R X' Z (TensorProduct.map a (pre R X b) (v ⊗ₜ[R] φ)) x =
      a (E R X Y (v ⊗ₜ[R] φ) (b x))
    rw [TensorProduct.map_tmul, E_tmul, E_tmul]
    exact (map_smul a (φ (b x)) v).symm
  · intro t t' h h'
    simp only [map_add, h, h']

variable {P P' ι ι' : Type u} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
  [Fintype ι] [Fintype ι']

def omega (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z) (a : Y →ₗ[R] Z) (A : P →ₗ[R] P')
    (hA : q.comp A = a.comp p) : LinearMap.ker p →ₗ[R] LinearMap.ker q :=
  (A.comp (LinearMap.ker p).subtype).codRestrict (LinearMap.ker q) (by
    intro v
    change q (A v.val) = 0
    exact (LinearMap.congr_fun hA v.val).trans
      ((congrArg a (show p v.val = 0 from v.property)).trans a.map_zero))

theorem tensor_square (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z) (a : Y →ₗ[R] Z) (A : P →ₗ[R] P')
    (hA : q.comp A = a.comp p) (b : X' →ₗ[R] X) (t : P ⊗[R] (X →ₗ[R] R)) :
    (q.rTensor (X' →ₗ[R] R)) (TensorProduct.map A (pre R X b) t) =
      TensorProduct.map a (pre R X b) ((p.rTensor (X →ₗ[R] R)) t) := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro v φ
    rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    exact congrArg (fun w : Z => w ⊗ₜ[R] pre R X b φ) (LinearMap.congr_fun hA v)
  · intro t t' h h'
    simp only [map_add, h, h']

theorem psi_natural (B : Module.Basis ι R P) (B' : Module.Basis ι' R P')
    (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z) (a : Y →ₗ[R] Z) (A : P →ₗ[R] P')
    (hA : q.comp A = a.comp p) (b : X' →ₗ[R] X) (g : X →ₗ[R] LinearMap.ker p) :
    (psi R X' B' q (((omega R p q a A hA).comp g).comp b)).val =
      TensorProduct.map a (pre R X b) (psi R X B p g).val := by
  let t := toTensor R X B ((LinearMap.ker p).subtype.comp g)
  let t' := toTensor R X' B' ((LinearMap.ker q).subtype.comp (((omega R p q a A hA).comp g).comp b))
  have he : E R X' P' t' = E R X' P' (TensorProduct.map A (pre R X b) t) := by
    change E R X' P' (toTensor R X' B' _) =
      E R X' P' (TensorProduct.map A (pre R X b) (toTensor R X B _))
    have hs : (LinearMap.ker q).subtype.comp (((omega R p q a A hA).comp g).comp b) =
        (A.comp ((LinearMap.ker p).subtype.comp g)).comp b := LinearMap.ext (fun _ => rfl)
    simpa only [E_toTensor, E_natural] using hs
  have ht : t' = TensorProduct.map A (pre R X b) t :=
    (toTensor_E R X' B' t').symm.trans
      ((congrArg (toTensor R X' B') he).trans (toTensor_E R X' B' _))
  change (q.rTensor (X' →ₗ[R] R)) t' =
    TensorProduct.map a (pre R X b) ((p.rTensor (X →ₗ[R] R)) t)
  rw [ht]
  exact tensor_square R X p q a A hA b t

def liftFree (B : Module.Basis ι R P) (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z)
    (hq : Function.Surjective q) (a : Y →ₗ[R] Z) : P →ₗ[R] P' :=
  B.constr R (fun j => Classical.choose (hq (a (p (B j)))))

omit [Fintype ι] in
theorem liftFree_square (B : Module.Basis ι R P) (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z)
    (hq : Function.Surjective q) (a : Y →ₗ[R] Z) :
    q.comp (liftFree R B p q hq a) = a.comp p := by
  apply B.ext
  intro j
  change q (B.constr R (fun i => Classical.choose (hq (a (p (B i))))) (B j)) = a (p (B j))
  rw [B.constr_basis]
  exact Classical.choose_spec (hq (a (p (B j))))

def actionStable (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z) (a : Y →ₗ[R] Z) (A : P →ₗ[R] P')
    (hA : q.comp A = a.comp p) (b : X' →ₗ[R] X) :
    ((X →ₗ[R] LinearMap.ker p) ⧸ LinearMap.range (E R X (LinearMap.ker p))) →ₗ[R]
    ((X' →ₗ[R] LinearMap.ker q) ⧸ LinearMap.range (E R X' (LinearMap.ker q))) :=
  (LinearMap.range (E R X (LinearMap.ker p))).mapQ
    (LinearMap.range (E R X' (LinearMap.ker q))) (both R X (omega R p q a A hA) b) (by
      intro g hg
      apply (range_iff_factors R X' (LinearMap.ker q) _).mpr
      obtain ⟨I, hI, fi, fo, h⟩ := (range_iff_factors R X (LinearMap.ker p) g).mp hg
      refine ⟨I, hI, fi.comp b, (omega R p q a A hA).comp fo, ?_⟩
      apply LinearMap.ext
      intro x
      exact congrArg (omega R p q a A hA) (LinearMap.congr_fun h (b x)))

def actionTensor (a : Y →ₗ[R] Z) (b : X' →ₗ[R] X) :
    LinearMap.ker (E R X Y) →ₗ[R] LinearMap.ker (E R X' Z) :=
  ((TensorProduct.map a (pre R X b)).comp (LinearMap.ker (E R X Y)).subtype).codRestrict
    (LinearMap.ker (E R X' Z)) (by
      intro t
      change E R X' Z (TensorProduct.map a (pre R X b) t.val) = 0
      simp only [E_natural, show E R X Y t.val = 0 from t.property, LinearMap.comp_zero,
        LinearMap.zero_comp])

theorem stableEquiv_natural (B : Module.Basis ι R P) (B' : Module.Basis ι' R P')
    (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (a : Y →ₗ[R] Z) (A : P →ₗ[R] P') (hA : q.comp A = a.comp p) (b : X' →ₗ[R] X)
    (z : (X →ₗ[R] LinearMap.ker p) ⧸ LinearMap.range (E R X (LinearMap.ker p))) :
    stableEquiv R X' B' q hq (actionStable R X p q a A hA b z) =
      actionTensor R X a b (stableEquiv R X B p hp z) := by
  obtain ⟨g, rfl⟩ := (LinearMap.range (E R X (LinearMap.ker p))).mkQ_surjective z
  apply Subtype.ext
  exact psi_natural R X B B' p q a A hA b g

theorem actionStable_sameLift (B : Module.Basis ι R P) (B' : Module.Basis ι' R P')
    (p : P →ₗ[R] Y) (q : P' →ₗ[R] Z) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (a : Y →ₗ[R] Z) (A A' : P →ₗ[R] P') (hA : q.comp A = a.comp p) (hA' : q.comp A' = a.comp p)
    (b : X' →ₗ[R] X) :
    actionStable R X p q a A hA b = actionStable R X p q a A' hA' b := by
  apply LinearMap.ext
  intro z
  apply (stableEquiv R X' B' q hq).injective
  rw [stableEquiv_natural R X B B' p q hp hq a A hA b z,
      stableEquiv_natural R X B B' p q hp hq a A' hA' b z]

end Variance
#print axioms stableEquiv_natural
#print axioms actionStable_sameLift
#print axioms psi_natural

#print axioms E_toTensor
#print axioms toTensor_E
#print axioms psi_zero_iff
#print axioms stableEquiv
end HigherReconstruction.OriginalSyzygyQuotientPC
