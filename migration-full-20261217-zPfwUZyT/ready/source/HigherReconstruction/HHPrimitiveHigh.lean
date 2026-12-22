import HigherReconstruction.HHPrimitiveResolved
import HigherReconstruction.HHPrimitiveBoundary

/-!
# §4: no unary change from a high-degree boundary

The nullary normalized cochain component exists in degree zero.
Accordingly the arity-one formula uses its degree hypothesis explicitly.
The exact primitive in degree n comes from Ext^{n+1} of independent
resolution pairs after dévissage and compatible adic lifting.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


/-- The actual unary formula before imposing the nonzero-degree
condition. In particular one cannot silently drop the nullary term. -/
theorem unary_boundary (minimal : ∀ a, M.m [a] = 0)
    (z : cochains k X M.g M.u p) (a : A) :
    (d M D p z).val (word [a]) =
    D.left (M.proj (Finsupp.single a 1)) (z.val (word [])) -
    D.right (M.proj (Finsupp.single a 1)) (z.val (word [])) := by
  have hr := right_term M D z.val [] a
  rw [List.nil_append,show degree M.g [] = 0 from rfl,sign_zero,one_smul] at hr
  have ins := insertion_letter M.g minimal (Finsupp.single a 1)
  rw [letter_single,one_smul] at ins
  rw [d_apply,delta_eq,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
      Model.b,ins,conv_τ_left,hr,map_zero,zero_add]

theorem unary_boundary_zero (minimal : ∀ a, M.m [a] = 0)
    (z : cochains k X M.g M.u p) (hp : p ≠ 0) (a : A) :
    (d M D p z).val (word [a]) = 0 := by
  have emp : z.val (word []) = 0 :=
    mem_cochains.mp z.property [] (.inr (by simp [degree,hp]))
  rw [unary_boundary minimal,emp,map_zero,map_zero,sub_zero]

variable [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  {Q J Z : Type u} [Ring Q] [Algebra k Q]
  {U : Model k J R} {P : DGSide U Q} (L : Resolutions P)
  (t : Transition M U) (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  (finite : letI := leftModule k R X; Module.Finite R X)
  (eig : EigenInput k) (cutoff : ℤ) (bound : ∀ i j, cutoff < j → Subsingleton (pairExt L i j))

include qi hI residue finite eig bound in
theorem primitive_above (hm : M.d₁ = 0) (hp : cutoff < p+1)
    (z : cochains k X M.g M.u (p+1)) (hz : d M (actions k R X) (p+1) z = 0) :
    ∃ v : cochains k X M.g M.u p, d M (actions k R X) p v = z := by
  obtain ⟨a,tower,comm,fin,_⟩ := central_data k R Z X finite
  letI := finite_residue k Z I residue
  exact bar_primitive M I hI (resolved_comparison L eig t hm qi p)
    (fun i => bound i _ hp) z hz

include qi hI residue finite eig bound in
theorem unary_above (minimal : ∀ a, M.m [a] = 0) (hm : M.d₁ = 0)
    (deep : q ≤ -2) (high : cutoff < -q)
    (z : cochains k X M.g M.u (-q)) (hz : d M (actions k R X) (-q) z = 0) :
    evOne z = 0 := by
  have vanish (r : ℤ) (hr : cutoff < r+1) (ne : r ≠ 0)
      (b : cochains k X M.g M.u (r+1)) (hb : d M (actions k R X) (r+1) b = 0)
      (a : A) : b.val (word [a]) = 0 := by
    obtain ⟨v,rfl⟩ := primitive_above L t qi I hI residue finite eig cutoff bound hm hr b hb
    exact unary_boundary_zero minimal v ne a
  apply top_ext
  intro a ha
  rw [ev_basis,LinearMap.zero_apply]
  have step : ∀ b : cochains k X M.g M.u ((-q-1)+1),
      d M (actions k R X) ((-q-1)+1) b = 0 → b.val (word [a]) = 0 :=
    fun b hb => vanish (-q-1) (by omega) (by omega) b hb a
  rw [sub_add_cancel] at step
  exact step z hz

#print axioms unary_boundary
#print axioms unary_boundary_zero
#print axioms primitive_above
#print axioms unary_above
end HigherReconstruction.HHPrimitive

