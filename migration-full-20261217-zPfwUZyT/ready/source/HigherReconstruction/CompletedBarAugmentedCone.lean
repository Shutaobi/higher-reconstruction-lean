import HigherReconstruction.CompletedBarFlatComplex
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The cone of a comparison of augmented resolutions

§6.1, lines 2600–2605. The degree-zero augmentations are to the same
actual module; the comparison induces the identity there by a
commuting square. No quasi-isomorphism or cone acyclicity is assumed.
The compatible product of modules in every cone degree is explicit.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarAugmentedCone

open LinearMap
open scoped TensorProduct
open HigherReconstruction.CompletedBarFlatComplex

universe v

variable {R : Type*} [CommRing R]
variable (C B : ℕ → Type v)
  [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (B n)]
  [∀ n, Module R (C n)] [∀ n, Module R (B n)]
variable (d : ∀ n : ℕ, C (n+1) →ₗ[R] C n)
variable (d' : ∀ n : ℕ, B (n+1) →ₗ[R] B n)

structure AugmentedExact {M : Type*} [AddCommGroup M] [Module R M]
    (aug : C 0 →ₗ[R] M) : Prop where
  onto : Function.Surjective aug
  zeroth : Function.Exact (d 0) aug
  steps : ∀ n, Function.Exact (d (n+1)) (d n)

structure ChainMap where
  f : ∀ n, C n →ₗ[R] B n
  comm : ∀ n x, f n (d n x) = d' n (f (n+1) x)

def Cone : ℕ → Type v
  | 0 => B 0
  | n+1 => C n × B (n+1)

instance coneAdd (n : ℕ) : AddCommGroup (Cone C B n) := by
  cases n <;> unfold Cone <;> infer_instance

instance coneMod (n : ℕ) : Module R (Cone C B n) := by
  cases n <;> unfold Cone <;> infer_instance

variable {C B d d'} (f : ChainMap C B d d')

def coneD : ∀ n, Cone C B (n+1) →ₗ[R] Cone C B n
  | 0 => (f.f 0).coprod (d' 0)
  | n+1 =>
    ((-d n).comp (LinearMap.fst R (C (n+1)) (B (n+2)))).prod
      ((f.f (n+1)).coprod (d' (n+1)))

@[simp] theorem coneD_zero (a : C 0) (b : B 1) :
    coneD f 0 (a,b) = f.f 0 a + d' 0 b := rfl

@[simp] theorem coneD_succ (n : ℕ) (a : C (n+1)) (b : B (n+2)) :
    coneD f (n+1) (a,b) = (-d n a, f.f (n+1) a + d' (n+1) b) := rfl

variable {M : Type*} [AddCommGroup M] [Module R M]
variable {aug : C 0 →ₗ[R] M} {aug' : B 0 →ₗ[R] M}

theorem cone_surj (hc : AugmentedExact C d aug) (hb : AugmentedExact B d' aug')
    (h : ∀ x, aug' (f.f 0 x) = aug x) : Function.Surjective (coneD f 0) := by
  intro z
  change B 0 at z
  obtain ⟨a,ha⟩ := hc.onto (aug' z)
  obtain ⟨b,hb'⟩ := (hb.zeroth (z-f.f 0 a)).mp (by rw [map_sub,h,ha,sub_self])
  refine ⟨(a,b),?_⟩
  rw [coneD_zero,hb',add_sub_cancel]

theorem cone_square (hc : AugmentedExact C d aug) (hb : AugmentedExact B d' aug') :
    ∀ n x, coneD f n (coneD f (n+1) x) = 0 := by
  intro n x
  cases n with
  | zero =>
    obtain ⟨a,b⟩ := x
    rw [coneD_succ,coneD_zero,map_neg,f.comm,map_add,(hb.steps 0).apply_apply_eq_zero,add_zero,
      neg_add_cancel]
  | succ n =>
    obtain ⟨a,b⟩ := x
    rw [coneD_succ,coneD_succ,map_neg,map_neg,f.comm,map_add,
      (hc.steps n).apply_apply_eq_zero,(hb.steps (n+1)).apply_apply_eq_zero,neg_zero,
      add_zero,neg_add_cancel]
    exact Prod.ext (neg_zero) rfl

/-- Exactness of the actual mapping cone follows from the augmentations
 and the chain identity, rather than assuming a quasi-isomorphism. -/
theorem cone_acyclic (hc : AugmentedExact C d aug) (hb : AugmentedExact B d' aug')
    (h : ∀ x, aug' (f.f 0 x) = aug x) :
    Acyclic (Cone C B) (coneD f) := by
  refine ⟨cone_surj f hc hb h,?_⟩
  intro n z
  constructor
  · intro hz
    cases n with
    | zero =>
      obtain ⟨a,b⟩ := z
      rw [coneD_zero] at hz
      have ha₀ := congrArg aug' hz
      rw [map_add,h,hb.zeroth.apply_apply_eq_zero,add_zero,map_zero] at ha₀
      obtain ⟨a',ha'⟩ := (hc.zeroth (-a)).mp (by rw [map_neg,ha₀,neg_zero])
      have hb₀ : d' 0 (b-f.f 1 a') = 0 := by
        rw [map_sub,← f.comm,ha',map_neg,sub_neg_eq_add,add_comm,hz]
      obtain ⟨b',hb'⟩ := (hb.steps 0 (b-f.f 1 a')).mp hb₀
      refine ⟨(a',b'),?_⟩
      rw [coneD_succ,ha',hb',neg_neg,add_sub_cancel]
    | succ n =>
      obtain ⟨a,b⟩ := z
      rw [coneD_succ] at hz
      have ha₀ : -d n a = 0 := congrArg Prod.fst hz
      have hb₀ : f.f (n+1) a + d' (n+1) b = 0 := congrArg Prod.snd hz
      obtain ⟨a',ha'⟩ := (hc.steps n (-a)).mp (by rw [map_neg,ha₀])
      have hb₁ : d' (n+1) (b-f.f (n+2) a') = 0 := by
        rw [map_sub,← f.comm,ha',map_neg,sub_neg_eq_add]
        exact (add_comm _ _).trans hb₀
      obtain ⟨b',hb'⟩ := (hb.steps (n+1) (b-f.f (n+2) a')).mp hb₁
      refine ⟨(a',b'),?_⟩
      rw [coneD_succ,ha',hb',neg_neg,add_sub_cancel]
  · rintro ⟨z,rfl⟩
    exact cone_square f hc hb n z


section Pair

variable {X Y U V : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  [Module R X] [Module R Y] [Module R U] [Module R V]

theorem prodRight_natural (l : X →ₗ[R] Y) (z : X ⊗[R] (U × V)) :
    TensorProduct.prodRight R R Y U V (l.rTensor (U×V) z) =
      (l.rTensor U (TensorProduct.prodRight R R X U V z).1,
        l.rTensor V (TensorProduct.prodRight R R X U V z).2) := by
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (Prod.ext rfl rfl : (0 : (Y ⊗[R] U) × (Y ⊗[R] V)) = (0,0))
  | tmul a b => rfl
  | add a b ha hb => simp [map_add,ha,hb,Prod.add_def]

theorem flat_pair [Module.Flat R U] [Module.Flat R V] : Module.Flat R (U × V) := by
  apply Module.Flat.iff_rTensor_injective'.mpr
  intro J a b hab
  have h := congrArg (TensorProduct.prodRight R R R U V) hab
  rw [prodRight_natural,prodRight_natural] at h
  apply (TensorProduct.prodRight R R J U V).injective
  apply Prod.ext
  · exact Module.Flat.rTensor_preserves_injective_linearMap J.subtype J.subtype_injective
      (congrArg Prod.fst h)
  · exact Module.Flat.rTensor_preserves_injective_linearMap J.subtype J.subtype_injective
      (congrArg Prod.snd h)

end Pair

theorem cone_flat (hC : ∀ n, Module.Flat R (C n)) (hB : ∀ n, Module.Flat R (B n)) :
    ∀ n, Module.Flat R (Cone C B n) := by
  intro n
  cases n with
  | zero => exact hB 0
  | succ n =>
    letI := hC n
    letI := hB (n+1)
    exact flat_pair

variable (W : Type v) [AddCommGroup W] [Module R W]

def tensorMap : ChainMap (fun n => C n ⊗[R] W) (fun n => B n ⊗[R] W)
    (fun n => (d n).rTensor W) (fun n => (d' n).rTensor W) where
  f n := (f.f n).rTensor W
  comm n z := by
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp,← LinearMap.rTensor_comp]
    congr 2
    exact LinearMap.ext (f.comm n)

def coneTensor : ∀ n, Cone C B n ⊗[R] W ≃ₗ[R]
    Cone (fun n => C n ⊗[R] W) (fun n => B n ⊗[R] W) n
  | 0 => LinearEquiv.refl R _
  | n+1 => TensorProduct.prodLeft R R (C n) (B (n+1)) W

theorem coneTensor_comm (n : ℕ) (z : Cone C B (n+1) ⊗[R] W) :
    coneTensor (C:=C) (B:=B) W n ((coneD f n).rTensor W z) =
      coneD (tensorMap f W) n (coneTensor (C:=C) (B:=B) W (n+1) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add,ha,hb]
  | tmul a b =>
    cases n with
    | zero =>
      obtain ⟨u,v⟩ := a
      change ((f.f 0 u + d' 0 v) ⊗ₜ[R] b) =
        (f.f 0 u ⊗ₜ[R] b) + (d' 0 v ⊗ₜ[R] b)
      exact TensorProduct.add_tmul _ _ _
    | succ n =>
      obtain ⟨u,v⟩ := a
      change ((-d n u) ⊗ₜ[R] b, (f.f (n+1) u + d' (n+1) v) ⊗ₜ[R] b) =
        (-(d n u ⊗ₜ[R] b), (f.f (n+1) u ⊗ₜ[R] b) + (d' (n+1) v ⊗ₜ[R] b))
      rw [TensorProduct.add_tmul,TensorProduct.neg_tmul]

/-- This is the tensor of the actual ordinary cone, transferred to the
cone of the termwise tensor comparison with its natural product
identifications. -/
theorem tensor_map_cone_acyclic
    (hc : AugmentedExact C d aug) (hb : AugmentedExact B d' aug')
    (h : ∀ x, aug' (f.f 0 x) = aug x)
    (hC : ∀ n, Module.Flat R (C n)) (hB : ∀ n, Module.Flat R (B n)) :
    Acyclic (Cone (fun n => C n ⊗[R] W) (fun n => B n ⊗[R] W))
      (coneD (tensorMap f W)) := by
  have ha := tensor_acyclic (Cone C B) (coneD f) (cone_acyclic f hc hb h) (cone_flat hC hB) W
  constructor
  · intro z
    obtain ⟨a,ha'⟩ := ha.top ((coneTensor (C:=C) (B:=B) W 0).symm z)
    refine ⟨coneTensor (C:=C) (B:=B) W 1 a,?_⟩
    rw [← coneTensor_comm,ha',LinearEquiv.apply_symm_apply]
  · intro n z
    obtain ⟨a, rfl⟩ := (coneTensor (C:=C) (B:=B) W (n+1)).surjective z
    constructor
    · intro hzero
      rw [← coneTensor_comm] at hzero
      have hzero' := (coneTensor (C:=C) (B:=B) W n).injective (hzero.trans (map_zero _).symm)
      obtain ⟨b,hb'⟩ := (ha.step n a).mp hzero'
      exact ⟨coneTensor (C:=C) (B:=B) W (n+2) b, by rw [← coneTensor_comm,hb']⟩
    · rintro ⟨b,hb'⟩
      obtain ⟨bb,rfl⟩ := (coneTensor (C:=C) (B:=B) W (n+2)).surjective b
      rw [← coneTensor_comm] at hb'
      have hb'' := (coneTensor (C:=C) (B:=B) W (n+1)).injective hb'
      rw [← coneTensor_comm,← hb'',(ha.step n).apply_apply_eq_zero,map_zero]


/-- Actual homogeneous cycles in the cohomological degree −n. -/
def cycles : (n : ℕ) → Submodule R (C n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (d n)

/-- This construction needs no proof of d²=0 to define the submodule
of cycle representatives that are boundaries. -/
def bd (n : ℕ) : Submodule R (cycles (C:=C) (d:=d) n) where
  carrier := {z | ∃ x, d n x = z.val}
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro z w ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy]; rfl⟩
  smul_mem' := by
    rintro c z ⟨x,hx⟩
    exact ⟨c • x,by rw [map_smul,hx]; rfl⟩

abbrev H (n : ℕ) := cycles (C:=C) (d:=d) n ⧸ bd (C:=C) (d:=d) n

def cyclesMap (n : ℕ) : cycles (C:=C) (d:=d) n →ₗ[R] cycles (C:=B) (d:=d') n where
  toFun x := ⟨f.f n x.val,by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      change d' n (f.f (n+1) x.val) = 0
      rw [← f.comm,show d n x.val = 0 from x.property,map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul _ _ _)

def cohomMap (n : ℕ) : H (C:=C) (d:=d) n →ₗ[R] H (C:=B) (d:=d') n :=
  (bd (C:=C) (d:=d) n).mapQ (bd (C:=B) (d:=d') n) (cyclesMap f n) (by
    rintro x ⟨a,ha⟩
    exact ⟨f.f (n+1) a,by rw [← f.comm,ha]; rfl⟩)

theorem lift_cycle (h : Acyclic (Cone C B) (coneD f))
    (n : ℕ) (z : cycles (C:=B) (d:=d') n) :
    ∃ a : cycles (C:=C) (d:=d) n, ∃ b, z.val - f.f n a.val = d' n b := by
  cases n with
  | zero =>
    obtain ⟨⟨a,b⟩,ha⟩ := h.top z.val
    rw [coneD_zero] at ha
    exact ⟨⟨a,Submodule.mem_top⟩,b,sub_eq_of_eq_add (ha.symm.trans (add_comm _ _))⟩
  | succ n =>
    have hzero : coneD f n (0,z.val) = 0 := by
      have he : d' n z.val = 0 := z.property
      cases n with
      | zero => rw [coneD_zero,map_zero,he,add_zero]
      | succ n =>
        rw [coneD_succ,map_zero,map_zero,he,neg_zero,add_zero]
        exact Prod.ext rfl rfl
    obtain ⟨⟨a,b⟩,ha⟩ := (h.step n ((0,z.val) : Cone C B (n+1))).mp hzero
    rw [coneD_succ] at ha
    have h₁ : -d n a = 0 := congrArg Prod.fst ha
    have h₂ : f.f (n+1) a + d' (n+1) b = z.val := congrArg Prod.snd ha
    exact ⟨⟨a,neg_eq_zero.mp h₁⟩,b,sub_eq_of_eq_add (h₂.symm.trans (add_comm _ _))⟩

theorem reflect_bd (h : Acyclic (Cone C B) (coneD f))
    (n : ℕ) (z : cycles (C:=C) (d:=d) n)
    (b : B (n+1)) (hb : f.f n z.val = d' n b) :
    ∃ a, d n a = z.val := by
  have hzero : coneD f n (z.val,-b) = 0 := by
    cases n with
    | zero => rw [coneD_zero,map_neg,hb,add_neg_cancel]
    | succ n =>
      have he : d n z.val = 0 := z.property
      rw [coneD_succ,he,map_neg,hb,add_neg_cancel,neg_zero]
      exact Prod.ext rfl rfl
  obtain ⟨⟨a,b'⟩,ha⟩ := (h.step n ((z.val,-b) : Cone C B (n+1))).mp hzero
  rw [coneD_succ] at ha
  exact ⟨-a,(map_neg (d n) a).trans (congrArg Prod.fst ha)⟩

theorem cohom_bijective_of_cone (h : Acyclic (Cone C B) (coneD f)) (n : ℕ) :
    Function.Bijective (cohomMap f n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro t
    induction t using Submodule.Quotient.induction_on with
    | _ z =>
      intro e
      rw [cohomMap, Submodule.mapQ_apply,Submodule.Quotient.mk_eq_zero] at e
      obtain ⟨b,hb⟩ := e
      rw [Submodule.Quotient.mk_eq_zero]
      exact reflect_bd f h n z b hb.symm
  · intro t
    induction t using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨a,b,hb⟩ := lift_cycle f h n z
      refine ⟨Submodule.Quotient.mk a,?_⟩
      rw [cohomMap,Submodule.mapQ_apply]
      symm
      rw [Submodule.Quotient.eq]
      exact ⟨b,hb.symm⟩

/-- Tensoring the resolution comparison with any ordinary module
induces the actual linear cohomology isomorphism in every degree. -/
def tensor_compare_cohom_iso
    (hc : AugmentedExact C d aug) (hb : AugmentedExact B d' aug')
    (h : ∀ x, aug' (f.f 0 x) = aug x)
    (hC : ∀ n, Module.Flat R (C n)) (hB : ∀ n, Module.Flat R (B n)) (n : ℕ) :
    H (C:=fun n => C n ⊗[R] W) (d:=fun n => (d n).rTensor W) n ≃ₗ[R]
      H (C:=fun n => B n ⊗[R] W) (d:=fun n => (d' n).rTensor W) n :=
  LinearEquiv.ofBijective (cohomMap (tensorMap f W) n)
    (cohom_bijective_of_cone (tensorMap f W) (tensor_map_cone_acyclic f W hc hb h hC hB) n)

#print axioms cone_square
#print axioms cone_acyclic
#print axioms flat_pair
#print axioms cone_flat
#print axioms coneTensor_comm
#print axioms tensor_map_cone_acyclic
#print axioms cohom_bijective_of_cone
#print axioms tensor_compare_cohom_iso

end HigherReconstruction.CompletedBarAugmentedCone
