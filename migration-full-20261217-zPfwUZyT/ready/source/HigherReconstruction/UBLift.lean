import HigherReconstruction.UBTau

/-!
# The dual of the quotient really is good truncation

A homogeneous functional in strictly negative degree factors
automatically. In degree zero it factors exactly when it is closed.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Unbounded

variable {A : Space k V} {B : Space k W}
namespace Space
variable (A)

def incl : Chain A.tau.pc A.pc where
  f := transpose A.q
  graded := by
    intro n l hl j hj x hx
    exact hl j hj _ (A.q_grade hx)
  comm _ := rfl

theorem incl_apply (l : Dual k A.quotient) (x : V) : A.incl.f l x = l (A.q x) := rfl

theorem continuous : @Continuous _ _ (weak k A.quotient) (weak k V) A.incl.f :=
  transpose_continuous _

theorem injective : Function.Injective A.incl.f := by
  intro l m he
  apply LinearMap.ext;intro y
  obtain ⟨x,rfl⟩ := A.onto y
  exact LinearMap.congr_fun he x

theorem reflect {n : ℤ} {l : Dual k A.quotient} (hl : A.incl.f l ∈ A.pc.C n) :
    l ∈ A.tau.pc.C n := by
  rintro i hi _ ⟨x,hx,rfl⟩
  exact hl _ hi _ hx

theorem factor {n : ℤ} {l : Dual k V} (hn : n ≤ 0) (hl : l ∈ A.pc.C n)
    (hz : n=0 → A.pc.d l=0) :
    ∃ y ∈ A.tau.pc.C n, A.incl.f y=l := by
  have hk : A.drop ≤ LinearMap.ker l := by
    apply A.killed
    · exact fun i hi x hx => hl i (by omega) x hx
    · intro x hx
      by_cases h : n=0
      · exact LinearMap.congr_fun (hz h) x
      · exact hl (1-1) (by omega) _ (A.shift hx)
  let u := A.drop.liftQ l hk
  have he : A.incl.f u=l := LinearMap.ext (fun _ => rfl)
  exact ⟨u,A.reflect (he.symm ▸ hl),he⟩

theorem image_zero (l : Dual k V) :
    (∃ y ∈ A.tau.pc.C 0, A.incl.f y=l) ↔ l∈A.pc.C 0 ∧ A.pc.d l=0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨A.incl.graded hy,?_⟩
    rw [← A.incl.comm,A.tau.pc_nonpos (n:=0+1) (by decide) (A.tau.pc.shift hy),map_zero]
  · exact fun h => A.factor le_rfl h.1 (fun _ => h.2)

theorem image_neg {n : ℤ} (hn : n < 0) (l : Dual k V) :
    (∃ y ∈ A.tau.pc.C n, A.incl.f y=l) ↔ l∈A.pc.C n := by
  constructor
  · rintro ⟨y,hy,rfl⟩;exact A.incl.graded hy
  · exact fun h => A.factor hn.le h (by omega)

theorem cochain_iff (l : Dual k V) :
    (∃ y, A.incl.f y=l) ↔ ∀ x ∈ A.drop, l x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ x hx
    have he : A.q x = 0 := A.q_drop hx
    rw [incl_apply,he,map_zero]
  · intro h;exact ⟨A.drop.liftQ l h,LinearMap.ext (fun _ => rfl)⟩

#print axioms factor
#print axioms image_neg
#print axioms image_zero
end Space
end Unbounded
end HigherReconstruction.PCDual
