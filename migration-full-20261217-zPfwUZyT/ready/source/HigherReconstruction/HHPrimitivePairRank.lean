import HigherReconstruction.HHPrimitiveModulo
import HigherReconstruction.HHPrimitiveResolved
import HigherReconstruction.HHLinearResolved

/-!
# §4.4: from an independent pair of dg resolutions to multiplicities

The Ext groups here are ResolvedH of independently chosen K-projective
resolutions. We retain k-linearity through the coefficient identification
and actual bar comparison, so equality of dimensions is transported
without any dimension or cohomology-comparison premise on the minimal side.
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

variable {Q Q' J J' C : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R} {E : Model k C R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition E U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (E.d₁_unary U' t'.amap)))

abbrev pairLinear (i : Pair k R) (r : ℤ) :=
  ResolvedH (L i.1) (rightAct k R i.2.carrier) r

variable [Module (Env k R) X] [IsScalarTower k (Env k R) X]

namespace AsHom
variable (a : AsHom k R X)

def linearTransport (M : Model k A R) :
    (linearBar M (actions k R X)).Hom (linearBar M (pairActions a.pair)) where
  app p :=
    { toFun := post M.g M.u p a.e.toLinearMap
      map_add' := (post M.g M.u p a.e.toLinearMap).map_add
      map_smul' := fun c x => Subtype.ext (LinearMap.ext fun z => a.e.map_smul c (x.val z)) }
  comm _ x := Subtype.ext (a.delta_transport M x.val)

def linearTransportH (M : Model k A R) (p : ℤ) :
    HH M (actions k R X) p ≃ₗ[k] HH M (pairActions a.pair) p :=
  (a.linearTransport M).comparison (p-1)
    (componentwise_bijective (a.transport M) (fun n =>
      ⟨post_injective M.g M.u n a.e.toLinearMap a.e.injective,
       post_surjective M.g M.u n a.e.toLinearMap a.e.surjective⟩) (p-1))

def linearPair (minimal : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
    (p : ℤ) : HH M (actions k R X) p ≃ₗ[k] pairLinear L a.pair p :=
  (a.linearTransportH M p).trans
    (eq42ExtLinear (L a.source) (rightAct k R a.target.carrier) t minimal qi p)

end AsHom

namespace StageData
variable {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f)
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (a₁ : SourceActions M q) (aN : SourceActions N q)
  (g : LowerArrow N M q) (inv : (s.arrow id0).Retracts g)
  (inv' : g.Retracts (s.arrow id0)) (w : Window E N q)
  (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
  (minE : E.d₁ = 0)

include s a₁ aN qi qi' inv inv' w fm fn minE in
theorem pair_iff (a : AsHom k R X) [FiniteDimensional k X]
    [FiniteDimensional k (pairLinear L a.pair (-q))]
    [FiniteDimensional k (pairLinear L' a.pair (-q))]
    (vm : Subsingleton (pairExt L a.pair (-q+1)))
    (ve : Subsingleton (pairExt L' a.pair (-q+1))) :
    Module.finrank k (Top k N.g q →ₗ[Env k R] X) = Module.finrank k (Top k M.g q →ₗ[Env k R] X) ↔
    Module.finrank k (pairLinear L' a.pair (-q)) =
      Module.finrank k (pairLinear L a.pair (-q)) := by
  let e := a.linearPair L t s.minimal_d₁ qi (-q)
  let e' := a.linearPair L' t' minE qi' (-q)
  letI := Module.Finite.of_injective e.toLinearMap e.injective
  letI := Module.Finite.of_injective e'.toLinearMap e'.injective
  have high {A J Q : Type u} [Ring Q] [Algebra k Q]
      {M : Model k A R} {U : Model k J R} {P : DGSide U Q} (L : Resolutions P)
      (t : Transition M U) (min : M.d₁ = 0)
      (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
      (v : Subsingleton (pairExt L a.pair (-q+1))) : Vanishes M (actions k R X) (-q) := by
    let h := a.linearPair L t min qi (-q+1)
    have hs : Subsingleton (HH M (actions k R X) (-q+1)) :=
      ⟨fun x y => h.injective (v.elim _ _)⟩
    unfold HH at hs
    rw [add_sub_cancel_right] at hs
    exact vanishes_iff.mpr hs
  rw [← e.finrank_eq,← e'.finrank_eq]
  exact s.full_matrix_iff id0 a₁ aN g inv inv' w (p := -q-1) (by omega)
    fm fn (high L t s.minimal_d₁ qi vm) (high L' t' minE qi' ve)

#print axioms AsHom.linearTransportH
#print axioms AsHom.linearPair
#print axioms pair_iff
end StageData
end HigherReconstruction.HHPrimitive

