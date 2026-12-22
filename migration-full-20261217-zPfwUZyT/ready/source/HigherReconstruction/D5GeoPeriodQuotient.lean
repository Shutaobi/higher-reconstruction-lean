import HigherReconstruction.D5GeoTotalPeriod

/-! The actual two-sided ideal (u−1) and the two consecutive
degree test. The latter would fail for unrestricted products of
homogeneous spaces; finite Laurent support is used on both ends. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

namespace Period
variable (p : Period L)

def ideal : Ideal (Total L) := Ideal.span {p.U - 1}

theorem factor {x : Total L} : x ∈ p.ideal ↔ ∃ y, p.U*y-y=x := by
  rw [ideal,Ideal.mem_span_singleton']
  exact exists_congr (fun y => by rw [mul_sub,mul_one,p.commute y])

instance idealTwo (p : Period L) : p.ideal.IsTwoSided where
  mul_mem_of_left := by
    intro x y hx
    obtain ⟨z,rfl⟩ := p.factor.mp hx
    exact p.factor.mpr ⟨z*y,by rw [sub_mul,mul_assoc]⟩

abbrev Target := Total L ⧸ p.ideal

def fold : Total L →ₐ[K] p.Target := Ideal.Quotient.mkₐ _ _

theorem fold_surj : Function.Surjective p.fold := Ideal.Quotient.mkₐ_surjective _ _

theorem fold_zero {z : Total L} : p.fold z = 0 ↔ ∃ y, p.U*y-y=z :=
  Ideal.Quotient.eq_zero_iff_mem.trans p.factor

theorem fold_period : p.fold p.U = 1 := by
  have h : p.fold (p.U-1)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rwa [map_sub,map_one,sub_eq_zero] at h

theorem fold_inverse : p.fold p.V = 1 := by
  have h := congrArg p.fold p.UV
  rwa [map_mul,p.fold_period,one_mul,map_one] at h

def π (n : ℤ) : H L n →ₗ[K] p.Target := p.fold.toLinearMap.comp (embed L n)

theorem π_apply (n : ℤ) (x : H L n) : p.π n x = p.fold (embed L n x) := rfl

theorem π_product {i j n : ℤ} (x : Cy L i) (y : Cy L j) (e : i+j=n) :
    p.π n (cls L n (product x y e)) = p.π i (cls L i x)*p.π j (cls L j y) := by
  rw [π_apply,π_apply,π_apply,embed_product,map_mul]

theorem sparse (n : ℤ) (z : Total L) (hz : p.fold z=0)
    (s : ∀ i, i < n ∨ n+1 < i → piece L i z=0) (j : ℤ) :
    piece L j z=0 := by
  obtain ⟨y,rfl⟩ := p.fold_zero.mp hz
  obtain ⟨lo,hi,fin⟩ := bounded y
  have eq (i : ℤ) (h : i < n ∨ n+1 < i) :
      p.U*piece L (i-2) y = piece L i y := by
    have g := s i h
    rwa [map_sub,U,shifted,sub_eq_zero] at g
  have lower (m : ℕ) : ∀ i : ℤ, i < n → i < lo+m → piece L i y = 0 := by
    induction m with
    | zero => exact fun i _ b => fin i (by omega)
    | succ m ih =>
      intro i h b
      rw [← eq i (.inl h),ih (i-2) (by omega) (by omega),mul_zero]
  have upper (m : ℕ) : ∀ i : ℤ, n ≤ i → hi-m < i → piece L i y = 0 := by
    induction m with
    | zero => exact fun i _ b => fin i (by omega)
    | succ m ih =>
      intro i h b
      apply p.mono
      have t := eq (i+2) (by omega)
      rwa [Int.add_sub_cancel,ih (i+2) (by omega) (by omega)] at t
  have vanish (i : ℤ) : piece L i y = 0 := by
    rcases lt_or_ge i n with h|h
    · exact lower ((i-lo).toNat+1) i h (by omega)
    · exact upper ((hi-i).toNat+1) i h (by omega)
  rw [map_sub,U,shifted,vanish,vanish,mul_zero,sub_zero]

theorem π_injective (n : ℤ) : Function.Injective (p.π n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply embed_injective L n
  have h := p.sparse n (embed L n x) hx (fun i t => miss (by omega) x) n
  rwa [hit,← map_zero (embed L n)] at h

theorem separation (a : H L 0) (b : H L 1) (e : p.π 0 a = p.π 1 b) : a = 0 := by
  have h : p.fold (embed L 0 a - embed L 1 b) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact e
  have s := p.sparse 0 _ h (fun i hi => by
    rw [map_sub,miss (by omega : 0 ≠ i),miss (by omega : 1 ≠ i),sub_zero]) 0
  rw [map_sub,hit,miss (by decide : (1:ℤ) ≠ 0),sub_zero] at s
  exact embed_injective L 0 (s.trans (map_zero _).symm)

end Period

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
