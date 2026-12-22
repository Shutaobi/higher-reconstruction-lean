import HigherReconstruction.HRFormsAmbient

/-! ## Seed -/
/-! A *finite* homogeneous expansion suffices at one exterior degree
and one filtration cut. No uniform bound in either variable is assumed.
The vector component is lifted to the actual positive space, so each
word can be supplied to the selected shifted coderivation equation. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I]
variable {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000

structure Seed (k I : Type) [Field k] [DecidableEq I] (W n : ℕ) (t : ℤ) where
  a : ℕ
  v : Weight.Pos k I W (t-a+1)
  ω : piece k n a

variable {t : ℤ}
def Seed.liftAt (m : ℕ) (z : Seed k I W n t) : AllIn k I W m n t :=
  Pi.single z.a
    (Weight.window k I W (t-z.a+1) m z.v ⊗ₜ[k] z.ω.val)

theorem Seed.hit (z : Seed k I W n t) (m : ℕ) :
    z.liftAt m z.a = Weight.window k I W (t-z.a+1) m z.v ⊗ₜ[k] z.ω.val :=
  Pi.single_eq_same _ _

theorem Seed.miss (z : Seed k I W n t) (m a : ℕ) (h : a ≠ z.a) :
    z.liftAt m a = 0 :=
  Pi.single_eq_of_ne h _

#print axioms Seed.hit
#print axioms Seed.miss
def Expanded (x : AllIn k I W m n t) : Prop :=
  ∃ j : ℕ, ∃ u : Fin j → Seed k I W n t, x = ∑ i, (u i).liftAt m

theorem Expanded.zero : Expanded (0 : AllIn k I W m n t) := by
  exact ⟨0,Fin.elim0,by simp⟩

theorem Expanded.add {x y : AllIn k I W m n t} (h : Expanded x) (g : Expanded y) :
    Expanded (x+y) := by
  obtain ⟨j,u,rfl⟩ := h
  obtain ⟨l,v,rfl⟩ := g
  exact ⟨j+l,Fin.append u v,by rw [Fin.sum_univ_add]; simp⟩

theorem expand_one (a : ℕ)
    (x : towerIn k I W (t-a) m ⊗[k] ↥(piece k n a)) :
    Expanded (t:=t) (m:=m) (n:=n) (I:=I) (W:=W)
      (LinearMap.single k (fun b : ℕ => IV k I W m n (t-b)) a
        ((piece k n a).subtype.lTensor (towerIn k I W (t-a) m) x)) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact Expanded.zero
  | add _ _ h g => rw [map_add,map_add]; exact h.add g
  | tmul v ω =>
    let z : Seed k I W n t := ⟨a,rep k I W (t-a+1) m v,ω⟩
    refine ⟨1,fun _ => z,?_⟩
    rw [Fintype.sum_unique,LinearMap.lTensor_tmul,LinearMap.single_apply]
    unfold Seed.liftAt
    dsimp only [z]
    rw [window_rep]
    rfl

theorem finite_expansion (b : ℕ)
    (x : ∀ a : ℕ, towerIn k I W (t-a) m ⊗[k] ↥(piece k n a)) :
    ∃ j : ℕ, ∃ u : Fin j → Seed k I W n t, ∀ a ≤ b,
      (piece k n a).subtype.lTensor (towerIn k I W (t-a) m) (x a) =
        (∑ i, (u i).liftAt m) a := by
  let w : AllIn k I W m n t :=
    fun a => (piece k n a).subtype.lTensor (towerIn k I W (t-a) m) (x a)
  let z := fun a : ℕ => LinearMap.single k (fun d : ℕ => IV k I W m n (t-d)) a (w a)
  have hg (s : Finset ℕ) : Expanded (∑ i ∈ s, z i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Expanded.zero
    | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (expand_one a (x a)).add ih
  obtain ⟨j,u,hu⟩ := hg (Finset.range (b+1))
  refine ⟨j,u,fun a ha => ?_⟩
  rw [← hu,Finset.sum_apply,Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega))]
  · simp only [z,LinearMap.single_apply, Pi.single_eq_same, w]
  · intro i _ h
    simp only [z,LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm h)]

#print axioms expand_one
#print axioms finite_expansion
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## Local -/
/-! Exterior locality and sparse evaluation. At most one exterior
profile can contribute on a tuple of homogeneous atoms. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000
variable (T : Series P W) (t : Fin r → ℤ) (h : 0<r)

theorem cut_congr_prefix (f : ℕ) (x y : ∀ i, AllIn k I W m n (t i))
    (hxy : ∀ i a, a≤f → x i a = y i a) :
    cutRow T t h m n f x = cutRow T t h m n f y := by
  rw [cutRow,MultilinearMap.sum_apply,MultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cutProfile,LinearMap.compMultilinearMap_apply,LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply,MultilinearMap.compLinearMap_apply]
  apply congrArg
  apply congrArg
  funext i
  exact hxy i _ (Nat.le_of_lt_succ (u.val i).isLt)

#print axioms cut_congr_prefix
variable (z : ∀ i, Seed k I W n (t i))

theorem profile_vanish (m : ℕ) (u : Profiles r f) (bad : ¬∀ i, (u.val i).val = (z i).a) :
    cutProfile T t h m n u (fun i => (z i).liftAt m) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp bad
  rw [cutProfile,LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
    MultilinearMap.map_coord_zero _ i ((z i).miss m _ hi),map_zero]

theorem cut_wrong (m : ℕ) (bad : ∑ i, (z i).a ≠ f) :
    cutRow T t h m n f (fun i => (z i).liftAt m) = 0 := by
  rw [cutRow,MultilinearMap.sum_apply]
  refine Finset.sum_eq_zero fun u _ => profile_vanish T t h z m u ?_
  intro hu
  exact bad ((Finset.sum_congr rfl (fun i _ => (hu i).symm)).trans u.property)

theorem cut_match (m : ℕ) (u : Profiles r f) (hu : ∀ i, (u.val i).val = (z i).a) :
    cutRow T t h m n f (fun i => (z i).liftAt m) =
      cutProfile T t h m n u (fun i => (z i).liftAt m) := by
  rw [cutRow,MultilinearMap.sum_apply]
  apply Finset.sum_eq_single_of_mem u (Finset.mem_univ _)
  intro v _ hne
  apply profile_vanish
  exact fun hv => hne (Subtype.ext (funext fun i => Fin.ext ((hv i).trans (hu i).symm)))

#print axioms profile_vanish
#print axioms cut_wrong
#print axioms cut_match
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end

/-! ## RawPure -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W m n r f : ℕ}
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 90000

variable (T : Series P W) (t : Fin r → ℤ) (h : 0<r)

theorem tuple_sum (e : Fin r → ℕ) (hf : ∑ i,e i = f) :
    (∑ i,(t i - (e i:ℤ))) = (∑ i,t i) - (f:ℤ) := by
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,hf]

theorem cut_at_pure (m : ℕ) (e : Fin r → ℕ) (hf : ∑ i,e i = f)
    (v : ∀ i, Weight.Pos k I W (t i-e i+1))
    (a : ∀ i, piece k n (e i)) :
    cutRow T t h m n f (fun i => Seed.liftAt m (t:=t i) ⟨e i,v i,a i⟩) =
      moveOutput P W m n (tuple_sum t e hf)
        (HRForms.atom (fun i => t i-e i) (fun i => (e i:ℤ))
          (outCut T (fun i => t i-e i) h m v) (fun i => (a i).val)) := by
  obtain ⟨u,hu,_⟩ := profiles_complete e hf
  have eu : (fun i => (u.val i).val) = e := funext hu
  subst e
  rw [cut_match T t h _ m u (fun i => rfl),cutProfile,LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply]
  apply congrArg
  let p := t-extDegrees u
  change rawSigned p (extDegrees u) (V:=Slots k I W p m) (B:=towerOut P W (∑ i,p i) m)
    (win T p h m) n (fun i => Seed.liftAt m (t:=t i) ⟨(u.val i).val,v i,a i⟩ (u.val i).val) = _
  simp only [Seed.liftAt,Pi.single_eq_same,rawSigned_pure]
  exact congrArg (fun b : towerOut P W (∑ i,p i) m =>
    HRForms.atom p (extDegrees u) b (fun i => (a i).val)) (win_at T p h (m:=m) v)

#print axioms tuple_sum
#print axioms cut_at_pure
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
