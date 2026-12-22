
import HigherReconstruction.GZLiteralRecognition
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Moser Jacobi
open scoped Classical
universe u
variable {k J : Type u} [Field k] [Fintype J]

abbrev BouquetPathZero (J : Type u) := PathDegree (gamma (bouquet J)) 0

def wordPoint (w : List J) : BouquetPathZero J :=
  ⟨orig w,by
    change -(wtG ((orig w).arrows) : ℤ) = 0
    rw [show (orig w).arrows = w.map original from rfl,wt_orig]; rfl⟩

omit [Fintype J] in
theorem wordPoint_surj : Function.Surjective (wordPoint (J:=J)) := by
  intro p
  have h := p.property
  change -(wtG p.val.arrows : ℤ) = 0 at h
  obtain ⟨w,hw⟩ := point_zero (p:=p.val) (by omega)
  exact ⟨w,Subtype.ext hw.symm⟩

omit [Fintype J] in
theorem wordPoint_length (w : List J) : pathLength (wordPoint w) = w.length := by
  change (w.map (original (I:=PUnit.{u+1}))).length = w.length
  simp

theorem readFormal_coeff (x : ZeroArray k (gamma (bouquet J))) (w : List J) :
    c k w (BouquetModel.readFormal x) = x (wordPoint w) := by
  change readList k J (series k J (extendLinear 0 x)) w = _
  rw [read_series]
  exact extendDegree_apply (degree _ _ _) 0 x (wordPoint w)

theorem readFormal_Van (n : ℕ) (x : ZeroArray k (gamma (bouquet J))) :
    Van (n+1) (BouquetModel.readFormal x) ↔ JetQuotient.cut pathLength n x = 0 := by
  constructor
  · intro H
    funext p
    obtain ⟨w,hw⟩ := wordPoint_surj p.val
    change x p.val = 0
    rw [← hw]
    exact (readFormal_coeff x w).symm.trans
      (H w (Nat.lt_succ_of_le (by simpa [← hw, wordPoint_length] using p.property)))
  · intro H w hw
    rw [readFormal_coeff]
    have h₀ : pathLength (wordPoint w) ≤ n := by rw [wordPoint_length]; omega
    exact congrFun H ⟨wordPoint w,h₀⟩

theorem readFormal_surj : Function.Surjective (BouquetModel.readFormal (k:=k) (J:=J)) := by
  intro f
  let x : ZeroArray k (gamma (bouquet J)) :=
    degreeProjection 0 (realize (readList k J (asFormal f).val))
  refine ⟨x,free_ext ?_⟩
  intro w
  rw [readFormal_coeff]
  change realize (readList k J (asFormal f).val) (orig w) = _
  exact congrFun (coeff_realize (readList k J (asFormal f).val)) w

namespace BouquetModel
variable {W : Moser.Series k J} (M : BouquetModel W)

theorem old_radical_power_cut (n : ℕ) (x : HZero M.E) :
    M.oldJacobi x ∈ (Ring.jacobson (JacRing W))^(n+1) ↔
      JetQuotient.read pathLength (boundariesZero M.E) n x = 0 := by
  rw [jac_power M.normal]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨p,rfl⟩ := readFormal_surj p
    rw [← M.oldJacobi_class] at he
    rw [← M.oldJacobi.injective he]
    rw [JetQuotient.read_mk,JetQuotient.finiteClass,LinearMap.comp_apply,(readFormal_Van n p).mp hp,map_zero]
  · obtain ⟨y,rfl⟩ := (boundariesZero M.E).mkQ_surjective x
    intro h
    rw [JetQuotient.read_mk] at h
    have hm : JetQuotient.cut pathLength n y ∈ (boundariesZero M.E).map (JetQuotient.cut pathLength n) :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨b,hb,he⟩ := hm
    refine ⟨readFormal (y-b),(readFormal_Van n (y-b)).mpr (by rw [map_sub,he,sub_self]),?_⟩
    have z : (boundariesZero M.E).mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    rw [← M.oldJacobi_class, map_sub,z,sub_zero]

end BouquetModel

#print axioms readFormal_Van
#print axioms BouquetModel.old_radical_power_cut
end HigherReconstruction.PCDual.GZ.Literal

