import HigherReconstruction.HHBarGoodCut

/-!
# §4: good truncation on graded pieces and at r = 0

Above the bottom one gets precisely Q^i. At the bottom one gets
Q^c/d(Q^{c−1}). In particular the whole c = 0 quotient is an ordinary
algebra canonically isomorphic to H⁰(Q), with zero differential.
-/

namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)


noncomputable def weightProjection (i : ℤ) : P.weight i →ₗ[k] P.truncW c i :=
  ((P.projCut c).toLinearMap.comp (P.weight i).subtype).codRestrict _
    (fun x => P.trunc_mem c x.property)

theorem weightProjection_surj (i : ℤ) : Function.Surjective (P.weightProjection c i) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx,rfl⟩ := P.trunc_repr c hy
  exact ⟨⟨x,hx⟩,rfl⟩

noncomputable def weightAbove (i : ℤ) (gt : c < i) :
    P.weight i ≃ₗ[k] P.truncW c i := by
  refine LinearEquiv.ofBijective (P.weightProjection c i) ⟨?_,P.weightProjection_surj c i⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact Subtype.ext ((P.projCut_above c gt x.property).mp (congrArg Subtype.val hx))

noncomputable def edgeInWeight : Submodule k (P.weight c) :=
  (P.edge c).comap (P.weight c).subtype

theorem edge_kernel : LinearMap.ker (P.weightProjection c c) = P.edgeInWeight c := by
  ext x
  rw [LinearMap.mem_ker,← Subtype.val_inj]
  exact P.projCut_at c x.property

noncomputable def weightBottom :
    (P.weight c ⧸ P.edgeInWeight c) ≃ₗ[k] P.truncW c c := by
  rw [← edge_kernel]
  exact (P.weightProjection c c).quotKerEquivOfSurjective (P.weightProjection_surj c c)

noncomputable def zeroMap : P.HZero →ₐ[k] P.Trunc 0 :=
  Ideal.Quotient.liftₐ P.boundaries ((P.projCut 0).comp P.degreeZero.val) (by
    intro x hx
    exact (P.projCut_at 0 (x:=x.val) x.property).mpr hx)

theorem zeroMap_mk (x : P.degreeZero) : P.zeroMap (P.classZero x) = P.projCut 0 x.val := rfl

theorem zeroMap_bijective : Function.Bijective P.zeroMap := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := P.classZero_surjective z
    exact (P.classZero_boundary x).mpr ((P.projCut_at 0 (x:=x.val) x.property).mp hz)
  · intro y
    obtain ⟨x,rfl⟩ := P.projCut_surj 0 y
    apply P.all_weights (L:=(LinearMap.range P.zeroMap.toLinearMap).comap
      (P.projCut 0).toLinearMap) _ x
    intro i hi z hz
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact ⟨0,(map_zero P.zeroMap).trans (P.projCut_below 0 lt hz).symm⟩
    exact ⟨P.classZero ⟨z,hz⟩,rfl⟩

noncomputable def truncZero : P.HZero ≃ₐ[k] P.Trunc 0 :=
  AlgEquiv.ofBijective P.zeroMap P.zeroMap_bijective

theorem truncZero_class (x : P.degreeZero) :
    P.truncZero (P.classZero x) = P.projCut 0 x.val := rfl

theorem truncD_zero : P.truncD 0 = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨a,rfl⟩ := P.truncZero.surjective y
  obtain ⟨x,rfl⟩ := P.classZero_surjective a
  rw [truncZero_class,truncD_mk,degreeZero_cycle,map_zero,LinearMap.zero_apply]

#print axioms weightAbove
#print axioms weightBottom
#print axioms truncZero
#print axioms truncD_zero
end HigherReconstruction.HHBarMap.DGSide

