import HigherReconstruction.DiagonalCreationIdeal

/-!
# Actual acyclicity of the augmented kernel

The correction for a new coordinate xᵢ is simply Hᵢ v. If a cycle is
xᵢv + Hᵢ w modulo the previous kernel, its error after this correction
is Hᵢ(w+dv); multiplication by xᵢ puts that error in the previous
kernel, so regularity puts it there already. This avoids any
assumed perturbation homotopy.
-/

namespace HigherReconstruction.DiagonalCreation
noncomputable section
open DiagonalTower DiagonalPowerBoxes MvPowerSeries
universe u v w
variable {A : Type u} {J : Type v} [CommRing A]
    {E : Cochain.{max u v,w} (R A J)}
namespace Data
variable (D : Data E)

theorem scalar_mem (s : Finset J) (n : ℤ) (i : J) (hi : i ∈ s)
    (t : List J) (x : E.X n) : (X i : R A J) • x ∈ D.W s n t := by
  induction t with
  | nil =>
    have he : (X i : R A J) ∈ powers A s 0 :=
      Ideal.subset_span ⟨i,hi,by simp⟩
    exact Submodule.smul_mem_smul he Submodule.mem_top
  | cons j t ih => exact D.mem_next _ _ _ _ ih

theorem d_mem (s : Finset J) (n : ℤ) (t : List J) (ht : ∀ i ∈ t, i ∈ s)
    {x : E.X n} (hx : x ∈ D.W s n t) : E.d n x ∈ D.W s (n+1) t := by
  induction t generalizing x with
  | nil => exact cut_map (E.d n) s 0 hx
  | cons i t ih =>
    obtain ⟨y,hy⟩ := (D.cons_iff _ _ _ _ _).mp hx
    have hd := ih (fun j hj => ht j (List.mem_cons_of_mem _ hj)) hy
    have he := (D.W s (n+1) t).add_mem hd
      (D.scalar_mem s (n+1) i (ht i List.mem_cons_self) t y)
    apply (D.cons_iff _ _ _ _ _).mpr
    refine ⟨-E.d (n+1) y,?_⟩
    rw [map_sub,← D.d i n y] at he
    rw [map_neg]
    convert he using 1
    abel

variable [DecidableEq J]

theorem expand (s : Finset J) (n : ℤ) (i : J) (t : List J) (x : E.X n) :
    x ∈ D.W (insert i s) n t ↔ ∃ v, x - (X i : R A J) • v ∈ D.W s n t := by
  induction t generalizing x with
  | nil =>
    rw [W,cut_insert,zero_add,pow_one]
    rfl
  | cons j t ih =>
    rw [cons_iff]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨v,hv⟩ := (ih _).mp hy
      exact ⟨v,(D.cons_iff _ _ _ _ _).mpr ⟨y,by rw [sub_right_comm];exact hv⟩⟩
    · rintro ⟨v,hv⟩
      obtain ⟨y,hy⟩ := (D.cons_iff _ _ _ _ _).mp hv
      exact ⟨y,(ih _).mpr ⟨v,by rw [sub_right_comm];exact hy⟩⟩

abbrev kernel (s : List J) (n : ℤ) := D.W s.toFinset n s

theorem kernel_d (s : List J) (n : ℤ) {x : E.X n} (hx : x ∈ D.kernel s n) :
    E.d n x ∈ D.kernel s (n+1) :=
  D.d_mem _ _ _ (fun _ hj => List.mem_toFinset.mpr hj) hx

theorem kernel_next (s : List J) (n : ℤ) (i : J) {x : E.X n}
    (hx : x ∈ D.kernel s n) : x ∈ D.kernel (i::s) n := by
  rw [kernel,List.toFinset_cons]
  apply D.mem_next
  exact (D.expand _ _ _ _ _).mpr ⟨0,by rw [smul_zero,sub_zero]; exact hx⟩

theorem kernel_exact (b : Based.{max u v,w,0} E) (s : List J) (hs : s.Nodup)
    (n : ℤ) (x : E.X (n+1)) (hx : E.d (n+1) x = 0) (hk : x ∈ D.kernel s (n+1)) :
    ∃ z : E.X n, E.d n z = x ∧ z ∈ D.kernel s n := by
  induction s generalizing x with
  | nil =>
    rw [kernel,W,List.toFinset_nil,cut_empty,Submodule.mem_bot] at hk
    exact ⟨0,(map_zero _).trans hk.symm,Submodule.zero_mem _⟩
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    rw [kernel,List.toFinset_cons,cons_iff] at hk
    obtain ⟨w,hw⟩ := hk
    obtain ⟨v,hv⟩ := (D.expand _ _ _ _ _).mp hw
    have hd := D.kernel_d s (n+1) hv
    have hz := D.H_mem s.toFinset (n+1) i s hd
    simp only [map_sub,hx,map_smul,eq_sub_of_add_eq (D.d i (n+1) w),
      D.nil,sub_zero,zero_sub,map_neg] at hz
    have he : D.H i (n+1) (w + E.d (n+1) v) ∈ D.kernel s (n+1) := by
      apply D.regular b s.toFinset i (by simpa using hi) s hs
      rw [map_add,smul_add]
      convert (D.kernel s (n+1)).neg_mem hz using 1
      abel
    have hnew : x - E.d n (D.H i n v) ∈ D.kernel s (n+1) := by
      rw [eq_sub_of_add_eq (D.d i n v)]
      have hh := (D.kernel s (n+1)).add_mem hv he
      rw [map_add] at hh
      convert hh using 1
      abel
    obtain ⟨z,hz,hkz⟩ := ih hs _ (by rw [map_sub,hx,E.dd,sub_zero]) hnew
    exact ⟨z+D.H i n v,by rw [map_add,hz,sub_add_cancel],
      Submodule.add_mem _ (D.kernel_next _ _ _ hkz) (D.image_mem _ _ _ _ _)⟩

#print axioms d_mem
#print axioms kernel_exact
end Data
end
end HigherReconstruction.DiagonalCreation
