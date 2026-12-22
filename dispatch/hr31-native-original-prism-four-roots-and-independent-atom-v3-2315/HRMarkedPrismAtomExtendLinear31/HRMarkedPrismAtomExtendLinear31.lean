import HigherReconstruction.DiagonalPaintExtend

/-! The original Palette atoms span the domain of each homogeneous
linear read. Coefficient comparison is allowed to land in another
frame: the proof only uses the source atom expansion. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Prism
universe u v w
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y : Bool} {p : ℤ}

namespace Palette
variable (R : Palette B W t)

theorem audit_atom_ext_linear31 {G : Type w} [AddCommGroup G] [Module k G]
    (f h : (B.hom x y).X p →ₗ[k] G)
    (e : ∀ a i, R.enc x y p a = letter₀ k i → f a = h a)
    (a : (B.hom x y).X p) : f a = h a := by
  let E := R.enc x y p
  obtain ⟨H,hH⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (R.inj _ _ _))
  have inv (b) : H (E b) = b := LinearMap.congr_fun hH b
  have ex : E a = ∑ i ∈ (E a).support, (E a i) • letter₀ k i := by
    simpa only [Finsupp.sum,letter₀,Finsupp.smul_single,smul_eq_mul,mul_one]
      using (Finsupp.sum_single (E a)).symm
  rw [← inv a,ex,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have v := R.grade a i hi
  obtain ⟨b,hb⟩ := R.onto x y p (letter₀ k i) (by rw [← v];exact atom_grade _ _)
  change E b = _ at hb
  rw [map_smul,map_smul,map_smul,← hb,inv,e _ _ hb]

#print axioms audit_atom_ext_linear31
end Palette
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
