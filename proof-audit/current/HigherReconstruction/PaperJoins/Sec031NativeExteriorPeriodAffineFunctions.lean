
import HigherReconstruction.PaperJoins.Sec031GenuineOddQTwoVanishesEntirelyOnEveryEvenWord

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.OddRoof.Taylor
open scoped Classical BigOperators

section AffineArithmetic
variable {F V W S : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {m : ℕ}

/-- This space consists of *total* degree-one functions of the period
variables, not multiaffine functions with cross terms. -/
def truePeriodAffine31 (F V : Type) [Field F] [AddCommGroup V] [Module F V] (m : ℕ) :
    Submodule F ((Fin m→ℤ)→V) where
  carrier := {f | ∃ (C:V) (L:Fin m→V), ∀ b,f b=C+∑ i,((b i:F)/2) • L i}
  zero_mem' := ⟨0,fun _=>0,by simp⟩
  add_mem' := by
    rintro f h ⟨C,L,fc⟩ ⟨D,M,hc⟩
    refine ⟨C+D,fun i=>L i+M i,?_⟩
    intro b
    rw [Pi.add_apply,fc,hc]
    simp only [smul_add,Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro a f ⟨C,L,fc⟩
    refine ⟨a • C,fun i=>a • L i,?_⟩
    intro b
    rw [Pi.smul_apply,fc,smul_add,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply smul_comm

theorem true_period_affine_const31 (v : V) :
    (fun _ : Fin m→ℤ => v) ∈ truePeriodAffine31 F V m :=
  ⟨v,fun _=>0,by simp⟩

theorem true_period_affine_linear31 (D : V→ₗ[F]W) (f : (Fin m→ℤ)→V)
    (hf : f∈truePeriodAffine31 F V m) : (fun b=>D (f b)) ∈ truePeriodAffine31 F W m := by
  obtain ⟨C,L,h⟩ := hf
  refine ⟨D C,fun i=>D (L i),?_⟩
  intro b
  change D (f b) = D C + ∑ i,((b i:F)/2) • D (L i)
  rw [h,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]

theorem true_period_affine_scalar_times_unit31 (t : (Fin m→ℤ)→F)
    (ht : t∈truePeriodAffine31 F F m) (v : V) :
    (fun b=>t b • v)∈truePeriodAffine31 F V m := by
  let M : F→ₗ[F]V := (LinearMap.id : F→ₗ[F]F).smulRight v
  exact true_period_affine_linear31 M t ht

theorem true_period_affine_sum31 {T : Type} (J : Finset T) (f : T→(Fin m→ℤ)→V)
    (h : ∀a∈J,f a∈truePeriodAffine31 F V m) :
    (fun b=>∑ i∈J,f i b)∈truePeriodAffine31 F V m := by
  have e : (fun b=>∑ i∈J,f i b) = ∑ i∈J,f i := by
    funext b
    rw [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ h

theorem true_period_affine_list31 {T : Type} (l : List T) (f : T→(Fin m→ℤ)→V)
    (h : ∀a∈l,f a∈truePeriodAffine31 F V m) :
    (fun b=>(l.map fun a=>f a b).sum)∈truePeriodAffine31 F V m := by
  induction l with
  | nil => exact true_period_affine_const31 0
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    exact (truePeriodAffine31 F V m).add_mem ha hl

theorem true_period_affine_finsupp_linear_combination31 {T : Type} (z : T→₀ F)
    (f : T→(Fin m→ℤ)→V) (hf : ∀i∈z.support,f i ∈ truePeriodAffine31 F V m) :
    (fun b=>Finsupp.linearCombination F (fun i=>f i b) z) ∈ truePeriodAffine31 F V m := by
  classical
  change (fun b=>∑ i∈z.support,z i • f i b)∈truePeriodAffine31 F V m
  exact true_period_affine_sum31 _ _ (fun i hi=>(truePeriodAffine31 F V m).smul_mem (z i) (hf i hi))

theorem true_period_affine_ground_coordinate31 (i : Fin m) :
    (fun b : Fin m→ℤ => (b i:F)/2)∈truePeriodAffine31 F F m := by
  classical
  refine ⟨0,fun j=>if i=j then 1 else 0,?_⟩
  intro b
  simp [smul_eq_mul,mul_ite]

abbrev nativeTaggedWord31 (S : Type) (m : ℕ) := List (S×((Fin m→ℤ)→ℤ))
def nativeEvaluatePeriodWord31 (w : nativeTaggedWord31 S m) (b : Fin m→ℤ) : List (S×ℤ) :=
  w.map fun a=>(a.1,a.2 b)

def nativeAdmissiblePeriodWord31 (F : Type) [Field F] (w : nativeTaggedWord31 S m) : Prop :=
  ∀ a∈w, (fun b : Fin m→ℤ=>(a.2 b:F)/2)∈truePeriodAffine31 F F m

private theorem native_half_integer_sum31 {T : Type} (w : List T) (f : T→ℤ) :
    (((w.map f).sum : ℤ) : F)/2 = (w.map (fun a : T => (f a:F)/2)).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div,ih]

theorem true_period_affine_merged_charge31 [CharZero F] (w : nativeTaggedWord31 S m) (c : ℤ)
    (h : nativeAdmissiblePeriodWord31 F w) :
    (fun b : Fin m→ℤ=>(((w.map fun a=>a.2 b).sum+2*c:ℤ):F)/2) ∈ truePeriodAffine31 F F m := by
  have a := true_period_affine_list31 (F:=F) w (fun z b=>(z.2 b:F)/2) h
  have b := true_period_affine_const31 (F:=F) (m:=m) (c:F)
  have eq : (fun t : Fin m→ℤ=>(((w.map fun a=>a.2 t).sum+2*c:ℤ):F)/2) =
      (fun t=>(w.map fun a=>(a.2 t:F)/2).sum) + (fun _=>(c:F)) := by
    funext t
    change ((((w.map fun a=>a.2 t).sum+2*c:ℤ):F)/2) =
      (w.map (fun a => (a.2 t:F)/2)).sum + (c:F)
    have hc : (2:F)*(c:F)/2 = (c:F) :=
      (div_eq_iff (by norm_num : (2:F)≠0)).mpr (mul_comm _ _)
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,add_div,native_half_integer_sum31,hc]
  rw [eq]
  exact (truePeriodAffine31 F F m).add_mem a b

#print axioms true_period_affine_merged_charge31
end AffineArithmetic
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
