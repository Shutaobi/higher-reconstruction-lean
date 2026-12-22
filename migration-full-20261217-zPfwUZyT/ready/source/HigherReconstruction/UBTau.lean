import HigherReconstruction.UBSpace

/-!
# Good truncation on tests

The degree-zero quotient by d(C¹) is essential: on the dual side
this retains Z⁰, rather than all of degree zero. All positive test
pieces are killed, not assumed to be zero initially.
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

def drop : Submodule k V :=
  (⨆ n : ℤ, ⨆ _ : 0 < n, A.C n) ⊔ (A.C 1).map A.d

abbrev quotient := V ⧸ A.drop
def q : V →ₗ[k] A.quotient := A.drop.mkQ

theorem onto : Function.Surjective A.q := A.drop.mkQ_surjective

theorem q_drop {x : V} (hx : x∈A.drop) : A.q x = 0 := by
  change x ∈ LinearMap.ker A.drop.mkQ
  rwa [Submodule.ker_mkQ]

theorem q_positive {n : ℤ} {x : V} (h : 0 < n) (hx : x∈A.C n) : A.q x = 0 := by
  apply A.q_drop
  have he : A.C n ≤ (⨆ n : ℤ, ⨆ _ : 0 < n, A.C n) := le_iSup₂ (f:=fun i : ℤ => fun _ : 0 < i => A.C i) n h
  exact (he.trans le_sup_left) hx

theorem q_zero_boundary {x : V} (hx : x∈A.C 1) : A.q (A.d x) = 0 := by
  apply A.q_drop
  exact (le_sup_right : (A.C 1).map A.d ≤ A.drop) ⟨x,hx,rfl⟩

theorem killed (f : V →ₗ[k] W) (hp : ∀ n, 0 < n → ∀ x ∈ A.C n, f x = 0)
    (hz : ∀ x∈A.C 1, f (A.d x) = 0) : A.drop ≤ LinearMap.ker f := by
  apply sup_le
  · exact iSup_le (fun n => iSup_le (fun h x hx => hp n h x hx))
  · rintro _ ⟨x,hx,rfl⟩;exact hz x hx

def quotientProj (n : ℤ) : Module.End k A.quotient :=
  A.drop.liftQ (A.q.comp (A.proj n)) (A.killed _ (by
    intro i hi x hx
    rw [LinearMap.comp_apply,A.onPiece hx]
    split
    · exact A.q_positive hi hx
    · rw [map_zero]) (by
    intro x hx
    rw [LinearMap.comp_apply,A.onPiece (A.shift hx)]
    split
    · exact A.q_zero_boundary hx
    · rw [map_zero]))

def quotientD : Module.End k A.quotient :=
  A.drop.liftQ (A.q.comp A.d) (A.killed _ (by
    intro i hi x hx
    rw [LinearMap.comp_apply]
    by_cases he : i=1
    · subst i;exact A.q_zero_boundary hx
    · exact A.q_positive (n:=i-1) (by omega) (A.shift hx)) (by
    intro x _
    rw [LinearMap.comp_apply,A.sq,map_zero]))

theorem quotientProj_apply (n : ℤ) (x : V) :
    A.quotientProj n (A.q x) = A.q (A.proj n x) := rfl

theorem quotientD_apply (x : V) : A.quotientD (A.q x) = A.q (A.d x) := rfl

def tau : Discrete k A.quotient where
  C n := (A.C n).map A.q
  proj := A.quotientProj
  image := by
    intro n x
    obtain ⟨v,rfl⟩ := A.onto x
    exact ⟨_,A.image n v,rfl⟩
  onPiece := by
    rintro i _ ⟨x,hx,rfl⟩ n
    rw [quotientProj_apply,A.onPiece hx]
    split <;> simp only [map_zero]
  cover := by
    rw [← Submodule.map_iSup,A.cover,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr A.onto
  nonpos := by rintro n _ h ⟨x,hx,rfl⟩;exact A.q_positive h hx
  d := A.quotientD
  sq := by
    intro x
    obtain ⟨v,rfl⟩ := A.onto x
    rw [quotientD_apply,quotientD_apply,A.sq,map_zero]
  shift := by rintro n _ ⟨x,hx,rfl⟩;exact ⟨_,A.shift hx,rfl⟩

theorem q_grade {i : ℤ} {x : V} (hx : x∈A.C i) : A.q x ∈ A.tau.C i :=
  ⟨x,hx,rfl⟩

theorem q_sign (x : V) : A.q (A.sign x) = A.tau.sign (A.q x) := by
  refine A.generate (fun v => A.q (A.sign v) = A.tau.sign (A.q v))
    (by simp only [map_zero]) (fun _ _ ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro n v hv
  rw [A.sign_on hv,map_smul,A.tau.sign_on (A.q_grade hv)]
  by_cases h : 0 < n
  · rw [A.q_positive h hv,smul_zero,smul_zero]
  · rw [parity,Discrete.parity,show n.natAbs=(-n).toNat by omega]

#print axioms tau
#print axioms q_sign
end Space
end Unbounded
end HigherReconstruction.PCDual
