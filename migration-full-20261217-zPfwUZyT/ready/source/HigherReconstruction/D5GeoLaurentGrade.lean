import HigherReconstruction.D5GeoLaurent

/-! Literal direct sum with split coefficient projections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Unroll
open HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.HHPrimitive.COS
universe u
variable {K W : Type u} [Field K] [Ring W] [Algebra K W]

namespace Data
variable (U : Data K W)

def atom (i : ℤ) : U.V i →ₗ[K] U.sheets :=
  ((mon K i).comp (U.V i).subtype).codRestrict U.sheets.toSubmodule
    (fun x => U.mon_mem x.property)

def grade (i : ℤ) : Submodule K U.sheets := LinearMap.range (U.atom i)

def coeff (i : ℤ) : U.sheets →ₗ[K] W where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem atom_val (i : ℤ) (x : U.V i) : (U.atom i x).val = mon K i x.val := rfl

theorem hit (i : ℤ) (x : U.V i) : U.coeff i (U.atom i x) = x.val := mon_hit (K:=K) i x.val
theorem miss {i j : ℤ} (h : i ≠ j) (x : U.V i) : U.coeff j (U.atom i x) = 0 := mon_miss (K:=K) h x.val

theorem inj (i : ℤ) : Function.Injective (U.atom i) := by
  intro x y h
  apply Subtype.ext
  rw [← U.hit,← U.hit i y,h]

theorem atom_mem (i : ℤ) (x : U.V i) : U.atom i x ∈ U.grade i := ⟨x,rfl⟩
theorem atom_one : U.atom 0 ⟨1,U.one⟩=1 := Subtype.ext (mon_one (K:=K) (W:=W))
theorem atom_mul (i j : ℤ) (x : U.V i) (y : U.V j) :
    U.atom i x * U.atom j y = U.atom (i+j) ⟨x.val*y.val,U.mul x.property y.property⟩ :=
  Subtype.ext (mon_mul (K:=K) i j x.val y.val)

theorem sum_atoms (x : U.sheets) :
    (∑ i ∈ Finsupp.support x.val, U.atom i ⟨x.val i,x.property i⟩)=x := by
  apply Subtype.ext
  change U.sheets.val (∑ i ∈ Finsupp.support x.val, U.atom i ⟨x.val i,x.property i⟩)=x.val
  rw [map_sum]
  exact Finsupp.sum_single x.val

theorem atoms {p : U.sheets → Prop} (x : U.sheets)
    (z : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (single : ∀ i a, p (U.atom i a)) : p x := by
  have h (s : Finset ℤ) : p (∑ i ∈ s, U.atom i ⟨x.val i,x.property i⟩) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using z
    | @insert j s ne ih =>
      rw [Finset.sum_insert ne]
      exact add _ _ (single j _) ih
  simpa only [U.sum_atoms] using h (Finsupp.support x.val)

theorem internal : DirectSum.IsInternal U.grade := by
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top U.grade).mpr
  constructor
  · intro i
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨a,rfl⟩ h
    have le : (⨆ j, ⨆ (_ : j ≠ i), U.grade j) ≤ LinearMap.ker (U.coeff i) := by
      refine iSup_le fun j => iSup_le fun ne => ?_
      rintro _ ⟨b,rfl⟩
      exact U.miss ne b
    have e : a=0 := Subtype.ext ((U.hit i a).symm.trans (le h))
    rw [e,map_zero]
  · apply top_unique
    intro x _
    exact U.atoms (p:=fun y => y ∈ ⨆ i, U.grade i) x (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) (fun i a => (le_iSup U.grade i) (U.atom_mem i a))

end Data

end Unroll
end HigherReconstruction.D5Contact.Formal.Geometry
