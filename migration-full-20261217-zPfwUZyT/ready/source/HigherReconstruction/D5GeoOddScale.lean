import HigherReconstruction.D5GeoCenterRatio

/-!
Only the odd summand is rescaled. The scalar commutes with the entire
target, not just the marked corner. This stronger condition is tracked
because rescaling by a unit of the latter alone would not suffice.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

namespace EvenChange
variable (p : EvenChange X Y φ) (s : Sˣ)

def restrictOdd : X.B ≃ₗ[K] Y.B where
  toFun b := ⟨p.ψ b,(p.odd b).mpr b.property⟩
  invFun c := ⟨p.ψ.symm c,(p.odd _).mp (by rw [LinearEquiv.apply_symm_apply]; exact c.property)⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def scaleOdd (Y : Fold K S W') (s : Sˣ) : Y.B ≃ₗ[K] Y.B where
  toFun := Y.L s
  invFun := Y.L (↑(s⁻¹) : S)
  left_inv b := Subtype.ext <|
    show Y.i (↑(s⁻¹) : S) * (Y.i s * b.val) = b.val by
      rw [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  right_inv b := Subtype.ext <|
    show Y.i s * (Y.i (↑(s⁻¹) : S) * b.val) = b.val by
      rw [← mul_assoc,← map_mul,Units.mul_inv,map_one,one_mul]
  map_add' b c := Subtype.ext (mul_add (Y.i s) b.val c.val)
  map_smul' t b := Subtype.ext (mul_smul_comm t (Y.i s) b.val)

variable (hs : ∀ v : W', Y.i s * v = v * Y.i s)

def adjusted : EvenChange X Y φ :=
  form φ (p.restrictOdd.trans (scaleOdd Y s)) (by
    intro a b
    apply Subtype.ext
    change Y.i s * p.ψ (X.i a*b.val) = Y.i (φ a) * (Y.i s * p.ψ b)
    rw [p.left,← mul_assoc,hs, mul_assoc]) (by
    intro a b
    apply Subtype.ext
    change Y.i s * p.ψ (b.val*X.i a) = Y.i s * p.ψ b * Y.i (φ a)
    rw [p.right,mul_assoc])

theorem adjusted_formula {b : W} (hb : b ∈ X.B) :
    (p.adjusted s hs).ψ b = Y.i s * p.ψ b := by
  have g := assemble_sum φ (p.restrictOdd.trans (scaleOdd Y s)) 0 ⟨b,hb⟩
  rw [map_zero,map_zero,map_zero,zero_add,zero_add] at g
  exact g

theorem adjusted_product {b c : W} (hb : b ∈ X.B) (hc : c ∈ X.B) :
    (p.adjusted s hs).ψ b * (p.adjusted s hs).ψ c = p.ψ b * p.ψ c * Y.i ((s:S)^2) := by
  rw [p.adjusted_formula s hs hb,p.adjusted_formula s hs hc,map_pow,pow_two]
  rw [hs (p.ψ b), hs (p.ψ c),mul_assoc,← mul_assoc (Y.i s),hs (p.ψ c)]
  simp only [mul_assoc]

theorem adjusted_generator {e : R} {w : W} (h : OddUnit X e w)
    (kill : p.defect h * Y.i ((s:S)^2) = Y.i (φ e))
    {b : W} (hb : b ∈ X.B) :
    (p.adjusted s hs).ψ b * (p.adjusted s hs).ψ w = (p.adjusted s hs).ψ (b*w) := by
  rw [p.adjusted_product s hs hb h.odd,p.product_defect h hb h.odd h.corner.2,
    mul_assoc,kill,← p.right,mul_assoc,h.corner.2]
  obtain ⟨r,hr⟩ := X.pair hb h.odd
  rw [← hr,p.marked,marked]

end EvenChange

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
