import HigherReconstruction.D5GeoEdgePair

/-! # Off-diagonal blocks and the nonlinear part of an arrow decomposition -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

variable {a : Weyl.Vec (Base K)}

abbrev Space (a : Weyl.Vec (Base K)) := A (ideal K) a
abbrev depth (a : Weyl.Vec (Base K)) := cut (ideal K) a
abbrev standard (a : Weyl.Vec (Base K)) := arr (ideal K) a
abbrev vertex (a : Weyl.Vec (Base K)) := vtx (ideal K) a

def Back (a : Weyl.Vec (Base K)) (p : Edge → Space a) : Prop :=
  ∀ j, vertex a (src (rev j))*p j=p j ∧ p j*vertex a (src j)=p j

def Deep (a : Weyl.Vec (Base K)) (n : ℕ) (p : Edge → Space a) : Prop :=
  ∀ j, p j ∈ depth a n

theorem Back.sub {p q : Edge → Space a} (h : Back a p) (g : Back a q) : Back a (p-q) := by
  intro j
  simp only [Pi.sub_apply,mul_sub,sub_mul,(h j).1,(h j).2,(g j).1,(g j).2,and_self]

theorem principal_back (a : Weyl.Vec (Base K)) (s : Edge → K) :
    Back a (principal a s) := by
  intro j
  simp [principal,vertex,vtx_arr,arr_vtx,rev_rev]

theorem nonlinear {p : Edge → Space a} (h : Back a p) :
    ∃ s : Edge → K, Deep a 2 (p - principal a s) := by
  choose y hy using fun j => surj (ideal K) a (p j)
  refine ⟨fun j => initial j (y j),?_⟩
  intro j
  refine (mem_cut _ _ _ _).mpr ⟨_,block_initial j (y j),?_⟩
  rw [map_sub,rawBlock,map_mul,map_mul,hy,map_smul]
  change vertex a (src (rev j))*p j*vertex a (src j) -
    principal a (fun j => initial j (y j)) j = p j - principal a _ j
  rw [(h j).1,(h j).2]

theorem deep_bracket {x y : Space a} {m n : ℕ} (hx : x ∈ depth a m)
    (hy : y ∈ depth a n) : bracket x y ∈ depth a (m+n) :=
  Submodule.sub_mem _ (in_cut_mul hx hy) (in_cut_prod hy hx (Nat.add_comm n m))

theorem deep_flux {U p : Edge → Space a} {m n : ℕ} (hu : Deep a m U)
    (hp : Deep a n p) : flux U p ∈ depth a (m+n) :=
  Submodule.sum_mem _ fun j _ => deep_bracket (hu j) (hp j)

theorem standard_one (a : Weyl.Vec (Base K)) : Deep a 1 (standard a) := in_cut_arr _ _


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
