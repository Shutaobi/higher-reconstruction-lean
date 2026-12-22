import HigherReconstruction.HHBarLiftGauge

/-!
# §4: the actual graded Leibniz rule for signed bar convolution

No trust in a tensor sign convention is needed: evaluating each convolution
on every word reduces the two derivation laws to the dg Leibniz rule at
the degree of its actual left factor.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
variable {k I J R R' A S Q : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A S} {P : DGSide M Q} {c : ℤ}
  {N : Model k I R} {N' : Model k J R'}


variable (P) (c) (g : I → ℤ)
  (A₀ B₀ H : Words k I →ₗ[k] P.Trunc c)

abbrev Pure (s : ℤ) (L : Words k I →ₗ[k] P.Trunc c) : Prop :=
  ∀ w, L (word w) ∈ P.truncW c (degree g w + s)

abbrev star (L K : Words k I →ₗ[k] P.Trunc c) := conv (LinearMap.mul k (P.Trunc c)) L K

theorem d_odd_even (gr : Pure P c g 1 B₀) :
    (P.truncD c).comp (star P c B₀ H) =
      star P c ((P.truncD c).comp B₀) H -
      star P c (B₀.comp (parity g)) ((P.truncD c).comp H) := by
  apply ext_word
  intro w
  rw [sub_eq_add_neg,star,star,star,← conv_neg₁]
  simp only [LinearMap.comp_apply,LinearMap.add_apply,conv_word,map_list_sum,List.map_map,
    Function.comp_def,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  rw [LinearMap.mul_apply',LinearMap.mul_apply',LinearMap.mul_apply',P.trunc_leibniz c (gr u),
    LinearMap.neg_apply,LinearMap.comp_apply,parity_word,map_smul,neg_mul,smul_mul_assoc,← neg_sign,neg_smul]

theorem d_even_odd (gr : Pure P c g 0 H) :
    (P.truncD c).comp (star P c (H.comp (parity g)) A₀) =
      star P c (((P.truncD c).comp H).comp (parity g)) A₀ +
      star P c H ((P.truncD c).comp A₀) := by
  apply ext_word
  intro w
  simp only [star,LinearMap.comp_apply,LinearMap.add_apply,conv_word,map_list_sum,List.map_map,
    Function.comp_def,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  have hu := gr u
  rw [add_zero] at hu
  rw [LinearMap.mul_apply',LinearMap.mul_apply',LinearMap.mul_apply',
    parity_word,map_smul,smul_mul_assoc,map_smul,P.trunc_leibniz c hu,smul_add,
    sign_smul_involutive,map_smul,smul_mul_assoc]

theorem pure_vec {s : ℤ} (gr : Pure P c g s H) {i : ℤ} {x : Words k I}
    (hx : x ∈ Homogeneous k g i) : H x ∈ P.truncW c (i+s) := by
  let V := (P.truncW c (i+s)).comap H
  change (LinearMap.id : Words k I →ₗ[k] Words k I) x ∈ V
  apply map_mem_of_single
  intro a ha
  have e : degree g (FreeMonoid.toList a) = i := (Finsupp.mem_supported k _).mp hx ha
  change H (word (FreeMonoid.toList a)) ∈ P.truncW c (i+s)
  rw [← e]
  exact gr _

theorem sum_members {X : Type u} [AddCommGroup X] [Module k X] {V : Submodule k X}
    {l : List X} (p : ∀ z ∈ l, z ∈ V) : l.sum ∈ V := by
  induction l with
  | nil => exact V.zero_mem
  | cons x xs ih =>
    rw [List.sum_cons]
    exact V.add_mem (p _ List.mem_cons_self) (ih fun y hy => p _ (List.mem_cons_of_mem _ hy))

theorem pure_star {s t : ℤ} (fx : Pure P c g s A₀) (fy : Pure P c g t B₀) :
    Pure P c g (s+t) (star P c A₀ B₀) := by
  intro w
  rw [star,conv_word]
  apply sum_members
  intro z hz
  obtain ⟨⟨l,r⟩,h,rfl⟩ := List.mem_map.mp hz
  rw [LinearMap.mul_apply',← mem_splits.mp h,degree_append,
    show degree g l + degree g r + (s+t) = (degree g l+s)+(degree g r+t) by omega]
  exact P.trunc_mul_grade c (fx l) (fy r)

theorem pure_parity {s : ℤ} (gr : Pure P c g s H) :
    Pure P c g s (H.comp (parity g)) := by
  intro w
  rw [LinearMap.comp_apply,parity_word,map_smul]
  exact Submodule.smul_mem _ _ (gr w)

theorem pure_residual (N : Model k I R)
    (ga : Pure P c N.g 1 A₀) (gb : Pure P c N.g 1 B₀) (gh : Pure P c N.g 0 H) :
    Pure P c N.g 1 (residual N (P.truncD c) A₀ B₀ H) := by
  intro w
  have dh := P.trunc_grade c (gh w)
  have hb := pure_vec P c N.g H gh (b_grade N w)
  have left := pure_star P c N.g B₀ H gb gh w
  have right := pure_star P c N.g _ A₀ (pure_parity P c N.g H gh) ga w
  simp only [add_zero,zero_add] at dh hb left right
  rw [residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.sub_mem _ (gb w) (ga w)) dh) hb) left) right

#print axioms d_odd_even
#print axioms d_even_odd
#print axioms pure_residual
end HigherReconstruction.HHBarMap.DGSide.Lift

