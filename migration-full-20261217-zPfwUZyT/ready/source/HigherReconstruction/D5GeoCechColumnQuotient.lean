import HigherReconstruction.HBSlot
import HigherReconstruction.HCDescend

/-! Recover a single completed marked column by the actual t-quotient of
the corresponding column in the unreduced endomorphism algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q L S : Type u} [CommRing R] [Ring Γ] [Algebra R Γ]
  [Ring P] [Algebra R P] [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]

def fixed (a b : Γ) : Submodule R Γ :=
  LinearMap.ker (sandwich R a b - LinearMap.id)

theorem mem_fixed (a b x : Γ) : x ∈ fixed (R:=R) a b ↔ a*x*b = x := by
  rw [fixed,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,sand_apply]

variable {i : Γ →ₐ[R] P} {d : P →ₗ[R] Q} {g : Q →ₗ[R] L} {t : R}
  (a b : Γ) (aa : a*a=a) (bb : b*b=b) (h : Function.Exact i.toLinearMap d)

def markedReduce : fixed (R:=R) a b →ₗ[R] column t d (i a) (i b) :=
  ((reduce t P).comp (i.toLinearMap.comp (fixed (R:=R) a b).subtype)).codRestrict _
    (fun x => slot h ((mem_fixed a b x.val).mp x.property))

theorem markedReduce_apply (x : fixed (R:=R) a b) :
    (markedReduce (t:=t) a b h x).val = reduce t P (i x.val) := rfl

private def projectFixed (x : Γ) : fixed (R:=R) a b :=
  ⟨a*x*b, (mem_fixed a b _).mpr (by
    calc
      a*(a*x*b)*b = (a*a)*x*(b*b) := by simp only [mul_assoc]
      _ = a*x*b := by rw [aa,bb])⟩

include aa bb in
theorem markedReduce_surj (e : Function.Exact d g) (reg : Regular t L) :
    Function.Surjective (markedReduce (t:=t) a b h) := by
  intro x
  have hx := (column_mem x.val).mp x.property
  obtain ⟨z,hz⟩ := (exact_cut h e reg x.val).mp hx.1
  obtain ⟨y,rfl⟩ := onto t Γ z
  refine ⟨projectFixed a b aa bb y,Subtype.ext ?_⟩
  change reduce t P (i (a*y*b)) = x.val
  rw [map_mul i,map_mul i,←sand_apply (R:=R) (i a) (i b) (i y),←cut_apply]
  rw [cut_apply] at hz
  change reduce t P (i y) = x.val at hz
  rw [hz,hx.2]

include aa bb in
theorem markedReduce_ker (inj : Function.Injective i) (reg : Regular t Q)
    (x : fixed (R:=R) a b) :
    markedReduce (t:=t) a b h x = 0 ↔ ∃ y : fixed (R:=R) a b, t • y = x := by
  constructor
  · intro hx
    have hz : cut t i.toLinearMap (reduce t Γ x.val) = 0 := congrArg Subtype.val hx
    have hzero : reduce t Γ x.val = 0 :=
      inject_cut inj h reg (hz.trans (map_zero _).symm)
    obtain ⟨y,hy⟩ := (zero t x.val).mp hzero
    refine ⟨projectFixed a b aa bb y,Subtype.ext ?_⟩
    change t • (a*y*b) = x.val
    rw [←sand_apply (R:=R) a b y,←map_smul,hy,sand_apply (R:=R)]
    exact (mem_fixed a b x.val).mp x.property
  · rintro ⟨y,rfl⟩
    rw [map_smul,column_time]

include aa bb in
theorem markedQuotient (inj : Function.Injective i) (e : Function.Exact d g)
    (reg₀ : Regular t Q) (reg₁ : Regular t L) :
    ∃ w : Mod t (fixed (R:=R) a b) ≃ₗ[R] column t d (i a) (i b),
      ∀ x, w (reduce t _ x) = markedReduce (t:=t) a b h x := by
  let f := markedReduce (t:=t) a b h
  have eq : multiples t (fixed (R:=R) a b) = LinearMap.ker f :=
    Submodule.ext fun x => (markedReduce_ker a b aa bb h inj reg₀ x).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ eq).trans (f.quotKerEquivOfSurjective
    (markedReduce_surj a b aa bb h e reg₁)), fun _ => rfl⟩

variable [CommRing S]
include aa bb in
theorem markedToCentre (f : FibreMap R S) (inj : Function.Injective i)
    (e : Function.Exact d g) (reg₀ : Regular f.t Q) (reg₁ : Regular f.t L)
    {A : Type u} [AddCommGroup A] [Module S A]
    (q : fixed (R:=R) a b →ₛₗ[f.q] A) (ontoA : Function.Surjective q)
    (kernelA : ∀ x, q x = 0 ↔ ∃ y, f.t • y = x) :
    letI := f.scalars (X:=column f.t d (i a) (i b)) (fun x => column_time x)
    ∃ w : column f.t d (i a) (i b) ≃ₗ[S] A,
      ∀ x, w (markedReduce (t:=f.t) a b h x) = q x := by
  letI := f.scalars (X:=column f.t d (i a) (i b)) (fun x => column_time x)
  obtain ⟨w,hw⟩ := f.compare q (markedReduce a b h) ontoA
    (markedReduce_surj a b aa bb h e reg₁)
    (fun x => (kernelA x).trans (markedReduce_ker a b aa bb h inj reg₀ x).symm)
    (fun r y => f.smul (fun x => column_time x) r y)
  exact ⟨w.symm, fun x => w.symm_apply_eq.mpr (hw x).symm⟩

#print axioms markedQuotient
#print axioms markedToCentre
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
