import HigherReconstruction.D5GeoCommutatorMap

/-!
# Telescoping cyclic words in the completed quotient

After each cut of the left word one arrow moves to the right word.
Thus the unresolved term vanishes in the chosen finite jet. Closedness
then removes the dependence of the eight witnesses on the jet.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R] (I : Ideal R) (b : Weyl.Vec R)

def near (n : ℕ) := LinearMap.range (adMap I b) ⊔ cut I b n

def onRight (y : A I b) : A I b →ₗ[R] A I b where
  toFun x := (diagram I b).proj (bracket x y)
  map_add' x z := by
    rw [← map_add];congr 1
    simp only [bracket,add_mul,mul_add]; abel
  map_smul' r x := by
    rw [RingHom.id_apply,← map_smul];congr 1
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem onRight_apply (x y : A I b) :
    onRight I b y x = (diagram I b).proj (bracket x y) := rfl

set_option maxHeartbeats 480000 in
theorem telescope (n r : ℕ) {m : ℕ} (le : n ≤ r+m)
    (x y : A I b) (hy : y ∈ cut I b m) : onRight I b y x ∈ near I b n := by
  induction r generalizing m x y with
  | zero =>
    have hz := antitone I b (show n≤m by omega) hy
    apply (le_sup_right : cut I b n ≤ near I b n)
    exact proj_cut I b ((cut I b n).sub_mem (in_cut_left x hz)
       (in_cut_right hz _))
  | succ r ih =>
    obtain ⟨s,u,ex⟩ := quotient_split x
    rw [ex,map_add,map_sum,map_sum]
    apply Submodule.add_mem
    · refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul,onRight_apply,show vtx I b i = (diagram I b).E i from rfl,
        Diagram.proj_vtx,smul_zero]
      exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun a _ => ?_
      rw [onRight_apply,bracket_prod,map_add]
      refine Submodule.add_mem _ ?_ (ih (m:=m+1) (by omega) (u a) (y*arr I b a)
        (in_cut_mul hy (in_cut_arr I b a)))
      exact (le_sup_left : LinearMap.range (adMap I b) ≤ near I b n) (singleton_mem I b a (u a*y))

theorem proj_comm (n : ℕ) :
    comms I b ≤ (near I b n).comap (diagram I b).proj := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,y,rfl⟩
  exact telescope I b n n (m:=0) (le_refl _) x y (in_cut_zero y)

theorem approx_proj (z : A I b) (h : tr I b z = 0) (n : ℕ) :
    (diagram I b).proj z ∈ near I b n := by
  have hz : z ∈ commClosure I b := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [commClosure,Submodule.mem_iInf] at hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hz n)
  rw [map_add]
  exact Submodule.add_mem _ (proj_comm I b n hx)
    ((le_sup_right : cut I b n ≤ near I b n) (proj_cut _ _ hy))

namespace Disk
open GenericDoubleRoot
variable {K : Type*} [Field K] {a : Weyl.Vec (Base K)}

theorem exact_arrow (z : A (ideal K) a) (hd : (diagram (ideal K) a).proj z=z)
    (hz : tr (ideal K) a z = 0) :
    ∃ p : Edge → A (ideal K) a, (diagram (ideal K) a).operator p=z ∧
      ∀ j, vtx (ideal K) a (src (rev j))*p j=p j ∧ p j*vtx (ideal K) a (src j)=p j := by
  have e := closed_ad a _ (approx_proj _ _ z hz)
  obtain ⟨p,hp⟩ := e
  rw [ad_apply,hd] at hp
  exact ⟨_,hp,fun j => ⟨Diagram.block_left (diagram (ideal K) a) j (π (ideal K) a (p j)),Diagram.block_right (diagram (ideal K) a) j (π (ideal K) a (p j))⟩⟩

variable [CharZero K]

theorem initial_decomposition (c : K) :
    ∃ p : Edge → Target K, (diagram (ideal K) (x K)).operator p=evaluated c ∧
      ∀ j, vtx (ideal K) (x K) (src (rev j))*p j=p j ∧
        p j*vtx (ideal K) (x K) (src j)=p j :=
  exact_arrow _ (Diagram.proj_Evalue _ _) (lift_condition _)

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
