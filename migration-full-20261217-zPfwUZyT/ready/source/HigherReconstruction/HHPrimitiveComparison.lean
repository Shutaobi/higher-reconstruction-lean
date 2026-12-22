import HigherReconstruction.HHPrimitiveSimple
import HigherReconstruction.HHPrimitiveStage
import HigherReconstruction.HHBarSimple

/-!
# §4, from the evaluated Q-bar resolution to the actual Pₙ lift

The cohomology equivalence for a finite simple bimodule is constructed
by postcomposition with its evaluation isomorphism, then by the actual
arity comparison over the given unary quasi-isomorphism, then by the
standard external *Q-side* bar resolution on simple right-module pairs.
No minimal-side comparison hypothesis survives.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarConcreteLifting
  HigherReconstruction.HHBarMap HigherReconstruction.Spine.Coefficients
  HigherReconstruction.HHArityCone

universe u v
variable {k R A B G V : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] [Module (Env k R) V] [IsScalarTower k (Env k R) V]

abbrev Pair (k R : Type u) [Field k] [Ring R] [Algebra k R] :=
  SimpleRight k R × SimpleRight k R

abbrev pairActions (i : Pair k R) : Actions k R (i.1.carrier →ₗ[k] i.2.carrier) :=
  homActions (rightAct k R i.1.carrier) (rightAct k R i.2.carrier)

namespace AsHom
variable (E : AsHom k R V)

def pair : Pair k R := (E.source,E.target)

theorem intertwine_left (a : R) (x : V) :
    E.e ((actions k R V).left a x) = (pairActions E.pair).left a (E.e x) :=
  LinearMap.ext (E.left a x)

theorem intertwine_right (a : R) (x : V) :
    E.e ((actions k R V).right a x) = (pairActions E.pair).right a (E.e x) :=
  LinearMap.ext (E.right a x)

theorem delta_intertwine {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (M : Model k A R) (L : Actions k R X) (L' : Actions k R Y) (F : X →ₗ[k] Y)
    (hl : ∀ a x, F (L.left a x) = L'.left a (F x))
    (hr : ∀ a x, F (L.right a x) = L'.right a (F x)) (φ : Words k A →ₗ[k] X) :
    F.comp (delta M L φ) = delta M L' (F.comp φ) := by
  apply ext_word
  intro w
  simp only [delta_eq, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    conv_word, LinearMap.flip_apply, map_add, map_sub, map_list_sum, List.map_map,
    Function.comp_def, hl, hr]

theorem delta_transport (M : Model k A R) (φ : Words k A →ₗ[k] V) :
    E.e.toLinearMap.comp (delta M (actions k R V) φ) =
      delta M (pairActions E.pair) (E.e.toLinearMap.comp φ) :=
  delta_intertwine M (actions k R V) (pairActions E.pair) E.e.toLinearMap
    E.intertwine_left E.intertwine_right φ

def transport (M : Model k A R) :
    (bar M (actions k R V)).Hom (bar M (pairActions E.pair)) where
  app p := post M.g M.u p E.e.toLinearMap
  comm _ x := Subtype.ext (E.delta_transport M x.val)

/-- This is induced by the actual coefficient map on quotient cohomology. -/
def transportH (M : Model k A R) (p : ℤ) :
    ((barDifferential M).slice p V).H ≃ (bar M (pairActions E.pair)).H p :=
  (AddEquiv.ofBijective ((E.transport M).onH p)
    (componentwise_bijective (E.transport M) (fun n =>
      ⟨post_injective M.g M.u n E.e.toLinearMap E.e.injective,
       post_surjective M.g M.u n E.e.toLinearMap E.e.surjective⟩) p)).toEquiv

end AsHom

variable {M : Model k A R} {N : Model k G R}

/-- External theorem only. Here p means the *first* degree of the Slice,
so the corresponding simple-pair Ext is in degree p+1. -/
abbrev QResolution (N : Model k G R) (Ext : Pair k R → ℤ → Type v) (p : ℤ) :=
  ∀ i : Pair k R, (evaluatedSystem (rightAct k R i.1.carrier)
    (rightAct k R i.2.carrier) N).H p ≃ Ext i (p+1)

variable {Ext : Pair k R → ℤ → Type v} {p : ℤ}

/-- The comparison appearing in the actual finite dévissage is no longer
assumed; it now follows from an external result on the Q side alone. -/
theorem comparison_of_Q (eig : EigenInput k) (t : Transition M N)
    (minimal : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (resolution : QResolution N Ext p) :
    (barDifferential M).SimpleComparison p (fun i => Ext i (p+1)) := by
  intro W _ _ _ _ _ _
  obtain ⟨E⟩ := simple_as_Hom k R W eig
  refine ⟨E.pair, ⟨(E.transportH M p).trans ?_⟩⟩
  exact eq42 (rightAct k R E.source.carrier) (rightAct k R E.target.carrier)
    t minimal qi p (resolution E.pair)

namespace StageData
variable {h : B → ℤ} {q : ℤ} {ops' : Arrays k B B} {f : Arrays k A B} {u' : B}
  (s : StageData M h q ops' f u')

include s in
theorem minimal_d₁ : M.d₁ = 0 := by
  apply Finsupp.lhom_ext
  intro a c
  change (Finsupp.linearCombination k (fun a : A => M.m [a])) (Finsupp.single a c) = 0
  rw [Finsupp.linearCombination_single, s.minimal, smul_zero]

variable {C : Type u} [CommRing C] [Algebra k C]
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]
  [Module C (Top k h q)] [IsScalarTower k C (Top k h q)]
  [SMulCommClass (Env k R) C (Top k h q)]
  (ends : Ends M (actions k R (Top k h q))
    (corestrict.comp (insertionBar h ops')) (truncateTaylor h (q+1) f))
  (I : Ideal C) [IsNoetherianRing C] [Module.Finite C (Top k h q)]
  [IsAdicComplete I C] [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
  (eig : EigenInput k) (t : Transition M N)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
  (resolution : QResolution N Ext (-q))
  (cutoff : ℤ) (above : cutoff < -q+1)
  (bound : ∀ i r, cutoff < r → Subsingleton (Ext i r))

include s ends hI eig qi resolution above bound in
/-- Direct witness of the exact type required by the concrete lifting
implementation. No vanishing or primitive over the minimal model is input. -/
theorem primitive_from_Q : Nonempty (Primitives M.g h q M.u M.m ops' f) :=
  s.adic_primitive ends I hI (comparison_of_Q eig t s.minimal_d₁ qi resolution)
    (fun i => bound i _ above)

include s ends hI eig qi resolution above bound in
/-- The strict lift theorem with only the Q-side Ext interface. -/
theorem lift_from_Q :
    ∃ c : Arrays k A B, IsStrictLift M.g h q M.u M.m ops' f u' c ∧
      (expand c).comp (stage M.g q) = expand c ∧ Coal (expand c) ∧
      (barOnStage h q ops').comp (expand c) = (expand c).comp (barOnStage M.g q M.m) :=
  s.adic_lift ends I hI (comparison_of_Q eig t s.minimal_d₁ qi resolution)
    (fun i => bound i _ above)

#print axioms AsHom.transportH
#print axioms comparison_of_Q
#print axioms primitive_from_Q
#print axioms lift_from_Q
end StageData
end HigherReconstruction.HHPrimitive

