import HigherReconstruction.HHCellExact
import HigherReconstruction.HHCellPath

/-!
# Killing the top cohomology with finitely many actual dg cells

Induct first on the gap to the cutoff and inside each degree on the
number of generators of the top cohomology. The module for the next
degree is *not* assumed finite; it is proved so for each individual
attachment by exactness and left Noetherianity.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

open HHArityCone.Opposite

section Generation
variable {B D : Type*} [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]

theorem tail_generates (f : B →ₗ[R] D) (hf : Function.Surjective f) {n : ℕ}
    (s : Fin (n+1) → B) (hs : Submodule.span R (Set.range s) = ⊤)
    (hk : f (s 0) = 0) :
    Submodule.span R (Set.range (fun i : Fin n => f (s i.succ))) = ⊤ := by
  let L := Submodule.span R (Set.range (fun i : Fin n => f (s i.succ)))
  have h : ⊤ ≤ L.comap f := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (s i) ∈ L
    cases i using Fin.cases with
    | zero => rw [hk]; exact Submodule.zero_mem _
    | succ i => exact Submodule.subset_span ⟨i,rfl⟩
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hf y
  exact h (Submodule.mem_top (x:=x))

theorem none_generates (s : Fin 0 → B) (hs : Submodule.span R (Set.range s) = ⊤) :
    ∀ x : B, x = 0 := by
  have e : Set.range s = ∅ := by
    ext x
    constructor
    · rintro ⟨i,_⟩
      exact Fin.elim0 i
    · simp
  rw [e,Submodule.span_empty] at hs
  intro x
  have h : x ∈ (⊤:Submodule R B) := Submodule.mem_top
  rwa [← hs,Submodule.mem_bot] at h
end Generation

variable (q : HHSemi.Presents P)
def Coherent (V : Target (oppositeSide P) X) : Prop := ∀ i, Module.Finite R (CH V q i)

def From (d l : ℤ) : Prop :=
  ∀ {Y : Type u} [AddCommGroup Y] [Module k Y] (V : Target (oppositeSide P) Y),
    Coherent q V → ExactFrom V l → Path (oppositeSide P) d V

variable [IsNoetherianRing R] (neg : ∀ i : ℤ, i < 0 → Module.Finite R (q.Graded i))

include neg in
theorem coherent_step {V : Target (oppositeSide P) X} {j : ℤ} (a : Cell V j)
    (h : Coherent q V) : Coherent q a.cone := by
  intro i
  exact a.finite q i (h i) ((lt_or_ge (i-j) 0).elim (neg _) (q.finite_nonnegative _))

include neg in
theorem kill_top (d j : ℤ) (lo : d-1 ≤ j) (hi : j < 0) (done : From q d (j+1))
    (n : ℕ) :
    ∀ {Y : Type u} [AddCommGroup Y] [Module k Y] (V : Target (oppositeSide P) Y),
      Coherent q V → ExactFrom V (j+2) → ∀ s : Fin n → CH V q (j+1),
      Submodule.span R (Set.range s) = ⊤ → Path (oppositeSide P) d V := by
  induction n with
  | zero =>
    intro Y _ _ V c ex s hs
    apply done V c
    rw [exact_iff] at ex ⊢
    intro i h
    by_cases e : i = j+1
    · subst i
      exact none_generates (B:=CH V q (j+1)) s hs
    · exact ex i (by omega)
  | succ n ih =>
    intro Y _ _ V c ex s hs
    obtain ⟨x,hx⟩ := cls_surjective V (j+1) (s 0)
    let a : Cell V j := ⟨x.val,x.property.1,x.property.2⟩
    have hk : a.incl q (j+1) (s 0) = 0 := by
      rw [← hx]
      exact a.kills q
    refine Path.next a lo hi (ih a.cone (coherent_step q neg a c)
      (a.preserves q _ ex (by omega)) (fun i => a.incl q _ (s i.succ)) ?_)
    exact tail_generates (a.incl q _) (a.onto q _ (by omega)) s hs hk

include neg in
theorem through (d : ℤ) (n : ℕ) (h : d+n ≤ 1) : From q d (d+n) := by
  induction n with
  | zero =>
    intro Y _ _ V _ ex
    exact Path.stop V (by simpa only [Nat.cast_zero,add_zero] using ex)
  | succ n ih =>
    intro Y _ _ V c ex
    let j : ℤ := d+n-1
    have step : From q d (j+1) := by
      rw [show j+1 = d+n by unfold j; omega]
      exact ih (by omega)
    haveI := c (j+1)
    obtain ⟨r,s,hs⟩ := Module.Finite.exists_fin (R:=R) (M:=CH V q (j+1))
    have ex' : ExactFrom V (j+2) := by
      rw [show j+2 = d+↑(n+1) by unfold j; omega]
      exact ex
    exact kill_top q neg d j (by unfold j; omega) (by unfold j; omega)
      step r V c ex' s hs

include neg in
theorem approximation (V : Target (oppositeSide P) X) (c : Coherent q V)
    (ex : ExactFrom V 1) (p : ℤ) : Path (oppositeSide P) (-p) V := by
  by_cases hp : 1 ≤ -p
  · exact Path.stop V (fun i hi => ex i (hp.trans hi))
  · have e : -p + ↑(p+1).toNat = 1 := by omega
    exact through q neg (-p) (p+1).toNat e.le V c (by rw [e]; exact ex)

end
end HigherReconstruction.HHCells
