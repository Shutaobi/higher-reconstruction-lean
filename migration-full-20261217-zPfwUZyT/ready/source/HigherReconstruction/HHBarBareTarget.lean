import HigherReconstruction.HHBarLiftConstruct
import HigherReconstruction.HHCOSPath

/-!
# §4: convolution on a bare dg target of arbitrary amplitude

The finite good-quotient comparison used the actual stage laws. For an
arbitrary middle object of a quasi-isomorphism zigzag we need only the
bare algebra laws, without a distinguished basis, augmentation or bound.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}

variable (X) (g : I → ℤ) (A₀ B₀ H : Words k I →ₗ[k] X.T)

abbrev Weight (s : ℤ) (L : Words k I →ₗ[k] X.T) : Prop :=
  ∀ w, L (word w) ∈ X.W (degree g w + s)

abbrev combine (L K : Words k I →ₗ[k] X.T) := conv (LinearMap.mul k (X.T)) L K

theorem dg_odd (gr : Weight X g 1 B₀) :
    (X.d).comp (combine X B₀ H) =
      combine X ((X.d).comp B₀) H -
      combine X (B₀.comp (parity g)) ((X.d).comp H) := by
  apply ext_word
  intro w
  rw [sub_eq_add_neg,combine,combine,combine,← conv_neg₁]
  simp only [LinearMap.comp_apply,LinearMap.add_apply,conv_word,map_list_sum,List.map_map,
    Function.comp_def,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  rw [LinearMap.mul_apply',LinearMap.mul_apply',LinearMap.mul_apply',X.valid.leibniz (gr u),
    LinearMap.neg_apply,LinearMap.comp_apply,parity_word,map_smul,neg_mul,smul_mul_assoc,← neg_sign,neg_smul]

theorem dg_even (gr : Weight X g 0 H) :
    (X.d).comp (combine X (H.comp (parity g)) A₀) =
      combine X (((X.d).comp H).comp (parity g)) A₀ +
      combine X H ((X.d).comp A₀) := by
  apply ext_word
  intro w
  simp only [combine,LinearMap.comp_apply,LinearMap.add_apply,conv_word,map_list_sum,List.map_map,
    Function.comp_def,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  have hu := gr u
  rw [add_zero] at hu
  rw [LinearMap.mul_apply',LinearMap.mul_apply',LinearMap.mul_apply',
    parity_word,map_smul,smul_mul_assoc,map_smul,X.valid.leibniz hu,smul_add,
    sign_smul_involutive,map_smul,smul_mul_assoc]

theorem weight_vec {s : ℤ} (gr : Weight X g s H) {i : ℤ} {x : Words k I}
    (hx : x ∈ Homogeneous k g i) : H x ∈ X.W (i+s) := by
  let V := (X.W (i+s)).comap H
  change (LinearMap.id : Words k I →ₗ[k] Words k I) x ∈ V
  apply map_mem_of_single
  intro a ha
  have e : degree g (FreeMonoid.toList a) = i := (Finsupp.mem_supported k _).mp hx ha
  change H (word (FreeMonoid.toList a)) ∈ X.W (i+s)
  rw [← e]
  exact gr _

theorem weight_combine {s t : ℤ} (fx : Weight X g s A₀) (fy : Weight X g t B₀) :
    Weight X g (s+t) (combine X A₀ B₀) := by
  intro w
  rw [combine,conv_word]
  apply sum_members
  intro z hz
  obtain ⟨⟨l,r⟩,h,rfl⟩ := List.mem_map.mp hz
  rw [LinearMap.mul_apply',← mem_splits.mp h,degree_append,
    show degree g l + degree g r + (s+t) = (degree g l+s)+(degree g r+t) by omega]
  exact X.valid.product (fx l) (fy r)

theorem weight_parity {s : ℤ} (gr : Weight X g s H) :
    Weight X g s (H.comp (parity g)) := by
  intro w
  rw [LinearMap.comp_apply,parity_word,map_smul]
  exact Submodule.smul_mem _ _ (gr w)

theorem weight_residual (N : Model k I R)
    (ga : Weight X N.g 1 A₀) (gb : Weight X N.g 1 B₀) (gh : Weight X N.g 0 H) :
    Weight X N.g 1 (residual N (X.d) A₀ B₀ H) := by
  intro w
  have dh := X.valid.shift (gh w)
  have hb := weight_vec X N.g H gh (b_grade N w)
  have left := weight_combine X N.g B₀ H gb gh w
  have right := weight_combine X N.g _ A₀ (weight_parity X N.g H gh) ga w
  simp only [add_zero,zero_add] at dh hb left right
  rw [residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.sub_mem _ (gb w) (ga w)) dh) hb) left) right


variable {X}
variable {A₀ B₀ C H : Words k I →ₗ[k] X.T}

set_option maxHeartbeats 680000 in
theorem top_bianchi (m : N.d₁ = 0)
    (ma : A₀.comp N.b = -((X.d).comp A₀) + quadratic N.g A₀)
    (mb : (X.d).comp B₀ = quadratic N.g B₀ - C - B₀.comp N.b)
    (gb : Weight X N.g 1 B₀) (gh : Weight X N.g 0 H)
    (za : A₀ (word []) = 0) (zb : B₀ (word []) = 0) (zh : H (word []) = 0)
    (w : List I)
    (vl : Fil w.length (residual N (X.d) A₀ B₀ H))
    (vc : Fil w.length C) :
    X.d (residual N (X.d) A₀ B₀ H (word w)) = - C (word w) := by
  have sq : (X.d).comp (X.d) = 0 := LinearMap.ext (X.valid.square)
  have a : (X.d).comp A₀ = quadratic N.g A₀ - A₀.comp N.b := by rw [ma]; abel
  have e := LinearMap.congr_fun (gauge_bianchi N _ A₀ B₀ H C sq a mb
    (dg_odd X N.g B₀ H gb) (dg_even X N.g A₀ H gh)) (word w)
  have zp : (B₀.comp (parity N.g)) (word []) = 0 := by
    rw [LinearMap.comp_apply,parity_word,map_smul,zb,smul_zero]
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,vl.kill (b_smaller N m w),
    LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.add_apply,conv_top_right zp vl,
    conv_top_left (fil_parity N.g vl) za,conv_top_left vc zh,add_zero,add_zero,sub_zero,zero_sub] at e
  exact e


#print axioms weight_residual
#print axioms top_bianchi
end HigherReconstruction.HHPrimitive.COS.Back

