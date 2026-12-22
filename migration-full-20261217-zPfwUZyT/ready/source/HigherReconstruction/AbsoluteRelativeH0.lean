import HigherReconstruction.AbsoluteOddH0

/-!
# Relative-to-absolute comparison in the same graded coordinates

For the period-relative resolution identify u_L=u_R, and *remove* η.
Simply setting s=1 in the unreduced absolute resolution and retaining
η would not give a resolution; a negative control proves this below.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture
open Finsupp
universe u
variable {k : Type u} [Field k]

abbrev Q (k : Type u) [Zero k] := Jets k × Jets k

def qProj : P k →ₗ[k] Q k := specialize.prodMap
  (specialize.comp (LinearMap.fst _ _ _))

def qSec : Q k →ₗ[k] P k := include0.prodMap
  ((LinearMap.inl _ _ _).comp include0)

theorem qProj_apply (x : P k) : qProj x = (specialize x.1,specialize x.2.1) := rfl
theorem qSec_apply (x : Q k) : qSec x = (include0 x.1,include0 x.2,0,0) := rfl

@[simp] theorem qProj_qSec (x : Q k) : qProj (qSec x) = x := by
  simp [qProj_apply,qSec_apply]

@[simp] theorem qProj_S (x : P k) : qProj (shiftS x) = qProj x := by
  simp [qProj_apply,shiftS_apply]

def qE (j : ℤ) : Q k →ₗ[k] Q k := if j%2=0 then LinearMap.id.prodMap 0
  else (0 : Jets k →ₗ[k] Jets k).prodMap LinearMap.id

def qA (j : ℤ) : Q k →ₗ[k] Q k :=
  if j%2=0 then (LinearMap.inr _ _ _).comp (LinearMap.fst _ _ _)
  else -((LinearMap.inr _ _ _).comp (LinearMap.fst _ _ _))

def qD (j : ℤ) : Q k →ₗ[k] Q k :=
  (qA j).comp ((lower k).prodMap (lower k))

theorem qD_apply (j : ℤ) (x : Q k) :
    qD j x = if j%2=0 then (0,lower k x.1) else (0,-lower k x.1) := by
  by_cases h : j%2=0 <;> simp [qD,qA,h]

@[simp] theorem qProj_E (j : ℤ) (x : P k) : qProj (shiftE j x) = qE j (qProj x) := by
  by_cases h : j%2=0 <;> simp [qE,shiftE_apply,qProj_apply,h]

@[simp] theorem qProj_A (j : ℤ) (x : P k) : qProj (shiftA j x) = qA j (qProj x) := by
  by_cases h : j%2=0 <;> simp [qA,shiftA,shiftA₀_apply,qProj_apply,h]

@[simp] theorem qProj_D (j : ℤ) (x : P k) : qProj (d j x) = qD j (qProj x) := by
  by_cases h : j%2=0 <;> simp [qD_apply,d,d₀_apply,qProj_apply,h]

@[simp] theorem qD_sq (j : ℤ) (x : Q k) : qD (j+1) (qD j x) = 0 := by
  by_cases h : j%2=0 <;> simp [qD_apply,h,parity_next]

def qAug : Q k →ₗ[k] k := (Finsupp.lapply 0).comp (LinearMap.fst _ _ _)
theorem qAug_apply (x : Q k) : qAug x = x.1 0 := rfl
theorem qAug_qProj (x : P k) : qAug (qProj x) = aug x := rfl
theorem qAug_surjective : Function.Surjective (qAug (k := k)) := by
  intro c; exact ⟨(single 0 c,0), by simp [qAug_apply]⟩

theorem relative_exact (j : ℤ) (x : Q k) :
    qD j x = 0 ∧ qAug x = 0 ↔ ∃ y, qD (j-1) y = x := by
  constructor
  · rintro ⟨hx,ha⟩
    have hl : lower k x.1 = 0 := by
      by_cases h : j%2=0 <;> simpa [qD_apply,h] using hx
    have hz := raise_lower (k := k) x.1
    rw [hl,show x.1 0 = 0 from ha,map_zero,single_zero,add_zero] at hz
    by_cases h : (j-1)%2=0
    · exact ⟨(raise k x.2,0),by simp [qD_apply,h,hz]⟩
    · exact ⟨(-raise k x.2,0),by simp [qD_apply,h,hz]⟩
  · rintro ⟨y,rfl⟩
    refine ⟨by simpa using qD_sq (j-1) y,?_⟩
    by_cases h : (j-1)%2=0 <;> simp [qD_apply,h,qAug_apply]

abbrev QFamily (k : Type u) [Field k] := ℤ → Q k →ₗ[k] k

def qPull : QFamily k →ₗ[k] Family k where
  toFun g j := (g j).comp qProj
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem qPull_apply (f : QFamily k) (j : ℤ) (x : P k) : qPull f j x = f j (qProj x) := rfl

def relCochains (k : Type u) [Field k] (t : ℤ) : Submodule k (QFamily k) :=
  (cochains k t).comap qPull

/-- Independent characterization: only u,e,a actions occur. -/
theorem relative_iff (t : ℤ) (f : QFamily k) :
    f ∈ relCochains k t ↔
    (∀ j, f (j+2) = f j) ∧
    (∀ j x, f (j+1) (qE j x) = if (j+t)%2=0 then sgn k t * f j x else 0) ∧
    (∀ j x, f (j+1) (qA j x) = 0) := by
  change Equivariant t (qPull f) ↔ _
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j; apply LinearMap.ext; intro x
      simpa [qPull_apply] using LinearMap.congr_fun (h.uAct j) (qSec x)
    · intro j x; simpa [qPull_apply] using h.eAct j (qSec x)
    · intro j x; simpa [qPull_apply] using h.aAct j (qSec x)
  · rintro ⟨hu,he,ha⟩
    constructor
    · intro j; apply LinearMap.ext; intro x; simp [qPull_apply,hu]
    · intro j x; simp [qPull_apply]
    · intro j x; simp [qPull_apply,he]
    · intro j x; simp [qPull_apply,ha]

def toAbsolute (t : ℤ) : relCochains k t →ₗ[k] cochains k t :=
  LinearMap.codRestrict _ (qPull.comp (relCochains k t).subtype) (fun f => f.property)

theorem toAbsolute_apply {t : ℤ} (f : relCochains k t) (j : ℤ) (x : P k) :
    (toAbsolute t f).val j x = f.val j (qProj x) := rfl

theorem toAbsolute_injective (t : ℤ) : Function.Injective (toAbsolute (k := k) t) := by
  intro f g h
  apply Subtype.ext; funext j; apply LinearMap.ext; intro x
  simpa [toAbsolute_apply] using congrArg (fun F : cochains k t => F.val j (qSec x)) h

theorem rel_annihilate_d {t : ℤ} (f : relCochains k t) (j i : ℤ) (x : Q k) :
    f.val j (qD i x) = 0 := by
  simpa [toAbsolute_apply] using annihilate_d (toAbsolute t f) j i (qSec x)

def relHomD (t : ℤ) : relCochains k t →ₗ[k] relCochains k (t+1) where
  toFun f := ⟨fun j => (-sgn k t) • ((f.val (j+1)).comp (qD j)), by
    have hz : (fun j => (-sgn k t) • ((f.val (j+1)).comp (qD j))) = (0 : QFamily k) := by
      funext j; apply LinearMap.ext; intro x; simp [rel_annihilate_d]
    rw [hz]; exact Submodule.zero_mem _⟩
  map_add' f g := by
    apply Subtype.ext; funext j; apply LinearMap.ext; intro x; simp [mul_add]
  map_smul' c f := by
    apply Subtype.ext; funext j; apply LinearMap.ext; intro x; simp [mul_left_comm]

theorem relHomD_zero (t : ℤ) : relHomD (k := k) t = 0 := by
  apply LinearMap.ext; intro f
  apply Subtype.ext; funext j; apply LinearMap.ext; intro x
  change (-sgn k t) • f.val (j+1) (qD j x) = (0 : k)
  simp [rel_annihilate_d]

def qIn : relCochains k (-1) →ₗ[k] relCochains k 0 := relHomD (-1)
def qOut : relCochains k 0 →ₗ[k] relCochains k 1 := relHomD 0
theorem qIn_zero : qIn (k := k) = 0 := relHomD_zero (-1)
theorem qOut_zero : qOut (k := k) = 0 := relHomD_zero 0
theorem rel_square (x : relCochains k (-1)) : qOut (qIn x) = 0 := by rw [qOut_zero]; rfl

abbrev RelativeH0 (k : Type u) [Field k] :=
  Cohomology (k := k) (X := relCochains k (-1)) (Y := relCochains k 0) (Z := relCochains k 1)
    (qIn (k := k)) (qOut (k := k)) (rel_square (k := k))

def relRepresentatives (k : Type u) [Field k] :=
  cycleQuotientEquiv (k := k) (X := relCochains k (-1)) (Y := relCochains k 0) (Z := relCochains k 1)
    (qIn (k := k)) (qOut (k := k)) (rel_square (k := k)) (qIn_zero (k := k)) (qOut_zero (k := k))

@[simp] theorem evalPS_zero (x : W k) : evalPS 0 x = 0 := by
  rw [evalPS_apply]
  generalize specialize x = z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => rw [map_add,h,h',add_zero]
  | single n c => simp

def qSeries (a : PowerSeries k) : QFamily k := fun _ =>
  (Finsupp.linearCombination k (fun n => PowerSeries.coeff n a)).comp (LinearMap.fst _ _ _)

theorem qPull_series (a : PowerSeries k) : qPull (qSeries a) = (writePS a 0).val := by
  funext j; apply LinearMap.ext; intro x
  rw [writePS_apply,evalPS_zero,ite_self,add_zero]; rfl

def relWrite (a : PowerSeries k) : relCochains k 0 := by
  refine ⟨qSeries a,?_⟩
  change qPull (qSeries a) ∈ cochains k 0
  rw [qPull_series]; exact (writePS a 0).property

@[simp] theorem abs_relWrite (a : PowerSeries k) : toAbsolute 0 (relWrite a) = writePS a 0 :=
  Subtype.ext (qPull_series a)

theorem eta_absRel (f : relCochains k 0) : (readPS (toAbsolute 0 f)).2 = 0 := by
  apply PowerSeries.ext; intro n
  simp [readPS,toAbsolute_apply,genH,qProj_apply]
  exact map_zero _

def relRead : relCochains k 0 →ₗ[k] PowerSeries k :=
  (LinearMap.fst _ _ _).comp ((absoluteCochainsEquiv k).toLinearMap.comp (toAbsolute 0))

theorem relRead_apply (f : relCochains k 0) : relRead f = (readPS (toAbsolute 0 f)).1 := rfl

theorem abs_relRead (f : relCochains k 0) : readPS (toAbsolute 0 f) = (relRead f,0) :=
  Prod.ext rfl (eta_absRel f)

theorem relRead_bijective : Function.Bijective (relRead (k := k)) := by
  constructor
  · intro f g h
    apply toAbsolute_injective 0; apply (absoluteCochainsEquiv k).injective
    change readPS (toAbsolute 0 f) = readPS (toAbsolute 0 g)
    rw [abs_relRead,abs_relRead,h]
  · intro a; exact ⟨relWrite a, by simp [relRead_apply]⟩

def relativeH0Equiv (k : Type u) [Field k] : RelativeH0 k ≃ₗ[k] PowerSeries k :=
  (relRepresentatives k).trans (LinearEquiv.ofBijective relRead relRead_bijective)

def compareH0 : RelativeH0 k →ₗ[k] AbsoluteH0 k :=
  (absRepresentatives k).symm.toLinearMap.comp
    ((toAbsolute 0).comp (relRepresentatives k).toLinearMap)

theorem compare_coordinates (c : RelativeH0 k) :
    absoluteH0Equiv k (compareH0 (k := k) c) = (relativeH0Equiv k c,0) := by
  change readPS ((absRepresentatives k) ((absRepresentatives k).symm
    (toAbsolute 0 (relRepresentatives k c)))) = (relRead (relRepresentatives k c),0)
  rw [LinearEquiv.apply_symm_apply,abs_relRead]

set_option maxHeartbeats 900000 in
theorem extra_factor (k : Type u) [Field k] :
    ∃ c : AbsoluteH0 k, absoluteH0Equiv k c = (0,1) ∧ c ∉ LinearMap.range (compareH0 (k := k)) := by
  refine ⟨(absoluteH0Equiv k).symm (0,1),LinearEquiv.apply_symm_apply _ _,?_⟩
  rintro ⟨x,hx⟩
  have h := compare_coordinates x
  rw [hx, LinearEquiv.apply_symm_apply] at h
  exact one_ne_zero (congrArg Prod.snd h)

/-- If one keeps η after naive scalar specialization, η p₀ survives,
contradicting exactness of that would-be resolution. -/
theorem naive_specialization_fails (k : Type u) [Field k] :
    let D := fun x : Jets k × Jets k × Jets k × Jets k =>
      ((0 : Jets k),lower k x.1,(0 : Jets k),-lower k x.2.2.1)
    ∃ x, D x = 0 ∧ x.1 0 = 0 ∧ ¬ ∃ y, -D y = x := by
  intro D; refine ⟨(0,0,single 0 1,0),by simp [D],rfl,?_⟩
  rintro ⟨y,hy⟩
  have h := congrArg (fun x : Jets k × Jets k × Jets k × Jets k => x.2.2.1 0) hy
  simp [D] at h

#print axioms relative_exact
#print axioms relative_iff
#print axioms relativeH0Equiv
#print axioms compare_coordinates
#print axioms extra_factor
#print axioms naive_specialization_fails
end HigherReconstruction.AbsoluteFixture
