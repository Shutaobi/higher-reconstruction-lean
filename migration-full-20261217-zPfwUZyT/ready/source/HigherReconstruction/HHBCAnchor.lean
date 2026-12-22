import HigherReconstruction.HHPrimitiveCoal
/-! The exact unbounded bar comparison through a marked dg anchor.
Only the two supplied strict-unital transfer arrows are used. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarNormalizedDefect HHBarMap
open scoped TensorProduct
universe u
variable {k A B C : Type u} [Field k]
  {a : A} {b : B} {c : C}
  (f : List A → Letters k B) (g : List B → Letters k C)

def through : List A → Letters k C := extract ((expand g).comp (expand f))

theorem bar : expand (through f g) = (expand g).comp (expand f) := by
  apply expand_extract
  · rw [LinearMap.comp_apply,show expand f 1 = 1 from expand_empty f]
    exact expand_empty g
  · calc
      _ = ((TensorProduct.map (expand g) (expand g)).comp deconcat).comp (expand f) := by
        rw [← LinearMap.comp_assoc,expand_is_coalgebra]
      _ = _ := by
        rw [LinearMap.comp_assoc,expand_is_coalgebra,← LinearMap.comp_assoc,TensorProduct.map_comp]

theorem strict (sf : Strict a b f) (sg : Strict b c g) : Strict a c (through f g) := by
  constructor
  · simp only [through,extract,LinearMap.comp_apply,expand_singleton,sf.unit,
      letter_single,one_smul,sg.unit,corestrict_word]
  · intro w hu hn
    apply Finsupp.ext
    intro i
    rw [through,extract,corestrict_coeff,coeff_eval,Finsupp.zero_apply]
    by_contra nz
    have hx := expand_preserves_degenerate g sg.higher sg.unit
      (expand_preserves_degenerate f sf.higher sf.unit (supported_word ⟨hu,hn⟩))
    have he := (Finsupp.mem_supported k _).mp hx (Finsupp.mem_support_iff.mpr nz)
    exact (by simp : ¬ 2 ≤ [i].length) he.2

private theorem expand_letter' {U V : Type*} (t : List U → Letters k V) (v : Letters k U) :
    expand t (letter v) = letter (unary t v) := by
  have u : (expand t).comp letter = letter.comp (unary t) := by
    apply Finsupp.lhom_ext
    intro i r
    rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,map_smul,map_smul]
    congr 1
    simp [letter_single]
  exact LinearMap.congr_fun u v

theorem first : unary (through f g) = (unary g).comp (unary f) := by
  apply Finsupp.lhom_ext
  intro i r
  rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by simp,map_smul,map_smul]
  congr 1
  rw [unary_single,LinearMap.comp_apply,unary_single,through,extract,
    LinearMap.comp_apply,expand_singleton,expand_letter']
  exact LinearMap.congr_fun Model.corestrict_letter_id _

theorem chain (dA : Words k A →ₗ[k] Words k A) (dB : Words k B →ₗ[k] Words k B)
    (dC : Words k C →ₗ[k] Words k C)
    (hf : (expand f).comp dA = dB.comp (expand f))
    (hg : (expand g).comp dB = dC.comp (expand g)) :
    (expand (through f g)).comp dA = dC.comp (expand (through f g)) := by
  rw [bar,LinearMap.comp_assoc,hf,← LinearMap.comp_assoc,hg,LinearMap.comp_assoc]

/-- The chosen forward arrow induces h₁, and the chosen reverse arrow
induces h₂⁻¹ on cycles. Compare through that very quotient, not an
independently chosen identification of the final two letter spaces. -/
theorem marked {Z H : Type*} [AddCommGroup Z] [Module k Z] [AddCommGroup H] [Module k H]
    (incl : Z →ₗ[k] Letters k B) (cls : Z →ₗ[k] H)
    (h₁ : Letters k A ≃ₗ[k] H) (h₂ : Letters k C ≃ₗ[k] H)
    (lift₁ : Letters k A →ₗ[k] Z) (lift_read : incl.comp lift₁ = unary f)
    (lift_class : cls.comp lift₁ = h₁.toLinearMap)
    (read₂ : (unary g).comp incl = h₂.symm.toLinearMap.comp cls) :
    unary (through f g) = (h₁.trans h₂.symm).toLinearMap := by
  rw [first,← lift_read,← LinearMap.comp_assoc,read₂,LinearMap.comp_assoc,lift_class]
  rfl

#print axioms bar
#print axioms strict
#print axioms first
#print axioms chain
#print axioms marked
end HigherReconstruction.HHPrimitive.Anchor
end
