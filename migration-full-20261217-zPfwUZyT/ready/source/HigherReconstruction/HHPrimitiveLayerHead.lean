import HigherReconstruction.HHPrimitiveRadical
import HigherReconstruction.HHPrimitivePairModule

/-!
# §4: comparison with the literal bimodule top of a suspended layer

(i) gives the whole bimodule isomorphism by evaluating the unary map.
For (iii) ⇒ (ii) we transport every pair (S,T) through Homₖ(S,T)
and the critical exact sequence, without assuming that a semisimple
decomposition or its multiplicities have already been identified.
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


theorem unary_cancel (u : Transition M N) (v : Transition N M)
    (inv : (expand v.f).comp (expand u.f) = LinearMap.id) (p : ℤ) :
    Function.LeftInverse (topUnary p v.grade) (topUnary p u.grade) := by
  intro x
  apply Subtype.ext
  apply read_letter_eq
  change letter (unary v.f (unary u.f (out k M.g p x))) = letter (out k M.g p x)
  rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,inv,LinearMap.id_apply]

section Layer
variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (aM : SourceActions M q) (aN : SourceActions N q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)

include aM aN m n deep in
theorem layer_of_extension (x : Frame M N q) (ex : ExtendsPair x) :
    Nonempty (Top k M.g q ≃ₗ[Env k R] Top k N.g q) := by
  obtain ⟨u,v,_,_,inv,inv',_,_⟩ := ex
  obtain ⟨L,hL⟩ := layer_linear aM aN m n deep u
  refine ⟨LinearEquiv.ofBijective L ?_⟩
  change Function.Bijective (L.restrictScalars k)
  rw [hL]
  exact ⟨(unary_cancel u v inv q).injective,(unary_cancel v u inv' q).surjective⟩

include aM aN m n deep in
theorem layerHead_of_extension (x : Frame M N q) (ex : ExtendsPair x) :
    Nonempty (Head k R (Top k M.g q) ≃ₗ[Env k R] Head k R (Top k N.g q)) :=
  ⟨Head.congr (layer_of_extension aM aN m n deep x ex).some⟩

end Layer

open Cut
variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)
variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (aM : SourceActions M q) (aN : SourceActions N q)
  (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))

set_option maxHeartbeats 1100000 in
include qi qi' m n deep aM aN fm fn in
theorem matrix_of_layerHead (x : Frame M N q)
    (heads : Nonempty (Head k R (Top k M.g q) ≃ₗ[Env k R] Head k R (Top k N.g q)))
    (i : Pair k R)
    [FiniteDimensional k (pairLinear L i (-q))] [FiniteDimensional k (pairLinear L' i (-q))]
    (vm : Subsingleton (pairExt L i (-q+1))) (ve : Subsingleton (pairExt L' i (-q+1))) :
    Module.finrank k (pairLinear L' i (-q)) = Module.finrank k (pairLinear L i (-q)) := by
  have h : q ≤ -1 := by omega
  let s := data x.f m n h deep x.e
  let w := window N n h
  letI := transfer (top N n h) R
  letI := transfer_tower (R := R) (top N n h)
  let aB := source N n h aN
  let iso := w.topEquiv aN aB n (minimal N n h) deep
  have fb := finite_transfer fn iso
  letI := Biaction.mod (pairActions i)
  letI := Biaction.tower (pairActions i)
  let a := i.asHom
  letI : FiniteDimensional k (pairLinear L a.pair (-q)) :=
    (inferInstance : FiniteDimensional k (pairLinear L i (-q)))
  letI : FiniteDimensional k (pairLinear L' a.pair (-q)) :=
    (inferInstance : FiniteDimensional k (pairLinear L' i (-q)))
  have equiv := Head.homIso (heads.some.trans (Head.congr iso)) a
  exact (s.pair_iff L L' t t' qi qi' (target x.f n h).id0 aM aB (domain x.g n h)
    (target_domain x.f x.g n h x.inv) (domain_target x.f x.g n h x.inv') w fm fb
    (minUnary n) a vm ve).mp equiv.finrank_eq

#print axioms unary_cancel
#print axioms layer_of_extension
#print axioms layerHead_of_extension
#print axioms matrix_of_layerHead
end HigherReconstruction.HHPrimitive

