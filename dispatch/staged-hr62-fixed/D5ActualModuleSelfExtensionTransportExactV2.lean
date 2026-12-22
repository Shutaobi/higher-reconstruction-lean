import D5ActualModuleSelfExtensionTransportArrows

/-! Reflect an ordinary actual module self-extension to the same
old U under the named transport, using full faithfulness and the
named isomorphism for the middle object. This transports the
kernel/epi data, not a conclusion about Ext or positive cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}
variable (F : Y.Modules ⥤ X.Modules) [F.Full] [F.Faithful] {U M : Y.Modules}
variable (S : NativeActualModuleSelfExtension (F.obj U)) (w : F.obj M ≅ S.middle)
variable (zero : ∀ A B : Y.Modules, F.map (0 : A ⟶ B) = 0)

def inverseExtension : NativeActualModuleSelfExtension U := by
  let i := inverseInclusion F S w
  let q := inverseQuotient F S w
  have hi : F.map i = S.inclusion ≫ w.inv := inverseInclusion_map F S w
  have hq : F.map q = w.hom ≫ S.quotient := inverseQuotient_map F S w
  letI : Mono S.inclusion := S.mono_inclusion
  letI : Epi S.quotient := S.epi_quotient
  haveI mi : Mono i := by
    constructor
    intro A a b h
    apply F.map_injective
    have h' := congrArg (fun g : A ⟶ M => F.map g) h
    change F.map (a ≫ i) = F.map (b ≫ i) at h'
    rw [F.map_comp, F.map_comp, hi] at h'
    exact (cancel_mono (S.inclusion ≫ w.inv)).mp h'
  haveI eq : Epi q := by
    constructor
    intro A a b h
    apply F.map_injective
    have h' := congrArg (fun g : M ⟶ A => F.map g) h
    change F.map (q ≫ a) = F.map (q ≫ b) at h'
    rw [F.map_comp, F.map_comp, hq] at h'
    exact (cancel_epi (w.hom ≫ S.quotient)).mp h'
  have z : i ≫ q = 0 := by
    apply F.map_injective
    rw [F.map_comp, hi, hq, zero, Category.assoc, Iso.inv_hom_id_assoc, S.comp_zero]
  have ker (A : Y.Modules) (f : A ⟶ M) (hf : f ≫ q = 0) :
      ∃! l : A ⟶ U, l ≫ i = f := by
    let g := F.map f ≫ w.hom
    have zg : g ≫ S.quotient = 0 := by
      change (F.map f ≫ w.hom) ≫ S.quotient = 0
      rw [Category.assoc, ← hq, ← F.map_comp, hf, zero]
    obtain ⟨t, ht, _⟩ := S.kernel (F.obj A) g zg
    let l := F.preimage t
    have read : l ≫ i = f := by
      apply F.map_injective
      change F.map (F.preimage t ≫ i) = F.map f
      rw [F.map_comp, F.map_preimage, hi, ← Category.assoc, ht]
      simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact ⟨l, read, fun v hv => (cancel_mono i).mp (hv.trans read.symm)⟩
  exact ⟨M, i, q, mi, eq, z, ker⟩

theorem inverseExtension_quotient : (inverseExtension F S w zero).quotient = inverseQuotient F S w :=
  rfl

theorem splits_of_inverseSplits (h : (inverseExtension F S w zero).Splits) : S.Splits := by
  obtain ⟨j, hj⟩ := h
  change j ≫ inverseQuotient F S w = 𝟙 U at hj
  refine ⟨F.map j ≫ w.hom, ?_⟩
  rw [Category.assoc, ← inverseQuotient_map F S w, ← F.map_comp, hj, F.map_id]

#print axioms inverseExtension
#print axioms inverseExtension_quotient
#print axioms splits_of_inverseSplits
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
