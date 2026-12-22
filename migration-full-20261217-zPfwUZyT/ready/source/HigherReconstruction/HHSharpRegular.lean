import HigherReconstruction.HHSharpLaurent
import HigherReconstruction.HHSharpExt

/-!
# The regular module cone of a single degree-zero parameter.

We use a true cellular dg resolution. Besides zero differential and the
image of the parameter in H⁰, the exactness criterion asks only for the
ordinary monomorphism and its ordinary image on the underlying algebra.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open HigherReconstruction.HHBarMap

def plainW (i : ℤ) : Submodule k (O k) := if i=0 then ⊤ else ⊥

theorem plain_zero : plainW k 0 = ⊤ := if_pos rfl
theorem plain_other (i : ℤ) (h : i ≠ 0) : plainW k i = ⊥ := if_neg h

theorem plain_internal : DirectSum.IsInternal (plainW k) := by
  apply internal_of_weight_projection _ (fun i => if i=0 then LinearMap.id else 0)
  · apply top_unique
    exact (plain_zero k).symm.le.trans (le_iSup (plainW k) 0)
  · intro i x hx
    split_ifs with h
    · rfl
    rw [plain_other k i h,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  · intro i j h x hx
    split_ifs with z
    · rw [plain_other k j (by omega),Submodule.mem_bot] at hx
      rw [hx,map_zero]
    · rfl

def plain : Grading k (O k) (O k) where
  W := plainW k
  π := AlgHom.id _ _
  internal := plain_internal k
  unit := by rw [plain_zero];trivial
  product := by
    intro i j x y hx hy
    by_cases a : i=0
    · rw [a,zero_add]
      by_cases b : j=0
      · rw [b,plain_zero];trivial
      rw [plain_other k j b,Submodule.mem_bot] at hy
      rw [hy,mul_zero];exact Submodule.zero_mem _
    rw [plain_other k i a,Submodule.mem_bot] at hx
    rw [hx,zero_mul];exact Submodule.zero_mem _
  nonpos i h := plain_other k i (by omega)
  kill i ne x hx := by rw [plain_other k i ne,Submodule.mem_bot] at hx; exact hx
  good := one_ne_zero

theorem plain_cut (c : ℤ) (hc : c ≤ 0) : (plain k).Concentrated c :=
  Grading.concentrated _ hc (fun i _ h => plain_other k i (by omega))
    ⟨fun x => ⟨x,rfl⟩,fun _ _ e => e⟩

variable {k}
variable {Q : Type u} [Ring Q] [Algebra k Q]

structure Parameter (D : Grading k Q (O k)) where
  a : Q
  mem : a ∈ D.W 0
  image : D.π a = t k

namespace Parameter
variable {D : Grading k Q (O k)} (B : Parameter D)

def cells : Cells D.side PUnit.{u+1} where
  zero := D.zero
  residue := residue k
  deg _ := 0
  a _ := B.a
  hom _ := by rw [D.weight_eq];exact B.mem
  aug _ := by change residue k (D.π B.a) = 0;rw [B.image,residue_t]

theorem attach (x : Option PUnit.{u+1} →₀ Q) :
    B.cells.attach x = B.a * x (some PUnit.unit) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hu hv => rw [map_add,hu,hv,Finsupp.add_apply,mul_add]
  | single i v =>
    cases i with
    | none => rw [Cells.attach_none,Finsupp.single_eq_of_ne (by simp),mul_zero]
    | some i =>
      cases i
      rw [Cells.attach_single,Finsupp.single_eq_same]
      rfl

theorem exact_of (mono : Function.Injective (fun x : Q => B.a * x))
    (ker : ∀ x, residue k (D.π x) = 0 → ∃ y, B.a * y = x) : B.cells.Exact := by
  constructor
  · intro x hx i
    cases i
    rw [B.attach] at hx
    exact mono (hx.trans (mul_zero B.a).symm)
  · intro x hx
    obtain ⟨y,hy⟩ := ker _ hx
    exact ⟨Finsupp.single (some PUnit.unit) y,by rw [B.attach,Finsupp.single_eq_same,hy]⟩

abbrev Ext := B.cells.Ext

def Pattern : Prop :=
  Module.finrank k (B.Ext 0) = 1 ∧ Module.finrank k (B.Ext 1) = 1 ∧
  ∀ p, p ≠ 0 → p ≠ 1 → Subsingleton (B.Ext p)

theorem pattern (H : B.cells.Exact) : B.Pattern := by
  refine ⟨?_,?_,?_⟩
  · apply B.cells.rank_one H 0 none (by simp [Cells.w])
    rintro (_|i) e
    · rfl
    change 0-1 = -(0:ℤ) at e;omega
  · apply B.cells.rank_one H 1 (some PUnit.unit) (by change 0-1 = -(1:ℤ);omega)
    rintro (_|i) e
    · change 0 = -(1:ℤ) at e;omega
    cases i;rfl
  · intro p pp qp
    apply B.cells.vanish H
    rintro (_|i)
    · change (0:ℤ) ≠ -p;omega
    · change (0:ℤ)-1 ≠ -p;omega

end Parameter

variable (k)
def plainParam : Parameter (plain k) where
  a := t k
  mem := by show t k ∈ plainW k 0;rw [plain_zero];trivial
  image := rfl

theorem plain_exact : (plainParam k).cells.Exact := by
  apply Parameter.exact_of
  · exact fun _ _ e => mul_left_cancel₀ (t_ne k) e
  · intro x hx
    obtain ⟨y,h⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff x = 0 from hx)
    exact ⟨y,h.symm⟩

theorem plain_ext : (plainParam k).Pattern := Parameter.pattern _ (plain_exact k)

end HigherReconstruction.HHSharp.Laurent
