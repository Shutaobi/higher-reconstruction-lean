import HigherReconstruction.HHPrimitiveLayerHead

/-!
# §4: conditions on the actual H^{1−d}(Q) bimodules

The quotient modules here are cycles modulo boundaries in Q, with the
two actions induced by literal multiplication by degree-zero lifts. The
equivalence with the suspended alphabet layer is the unary map of the
specified minimal-model comparison.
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


open Cut
variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))



def cohomModule (hP : HHSemi.Presents P) (i : ℤ) :
    Module (Env k R) (HHSemi.Cohom P i) :=
  Module.compHom _ (hP.envAlg i).toRingHom

theorem cohomTower (hP : HHSemi.Presents P) (i : ℤ) :
    letI := cohomModule hP i
    IsScalarTower k (Env k R) (HHSemi.Cohom P i) := by
  letI := cohomModule hP i
  constructor
  intro c r x
  change hP.envAlg i (c • r) x = c • hP.envAlg i r x
  rw [map_smul,LinearMap.smul_apply]

def cohomIso (hP : HHSemi.Presents P) (t : Transition M U)
    (m : ∀ a, M.m [a] = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
    (q : ℤ) :
    letI := Layer.envModule P t (minUnary m) q hP qi
    letI := cohomModule hP (q+1)
    Top k M.g q ≃ₗ[Env k R] HHSemi.Cohom P (q+1) := by
  letI := Layer.envModule P t (minUnary m) q hP qi
  letI := cohomModule hP (q+1)
  let L : Top k M.g q →ₗ[Env k R] HHSemi.Cohom P (q+1) := {
    toFun := Layer.onH P t (minUnary m) q
    map_add' := map_add _
    map_smul' := Layer.action_eval P t (minUnary m) qi q hP }
  exact LinearEquiv.ofBijective L (Layer.equiv P t (minUnary m) q qi).bijective

def SameLayer (hP : HHSemi.Presents P) (hP' : HHSemi.Presents P') (i : ℤ) : Prop :=
  letI := cohomModule hP i
  letI := cohomModule hP' i
  Nonempty (HHSemi.Cohom P i ≃ₗ[Env k R] HHSemi.Cohom P' i)

def SameHead (hP : HHSemi.Presents P) (hP' : HHSemi.Presents P') (i : ℤ) : Prop :=
  letI := cohomModule hP i
  letI := cohomModule hP' i
  Nonempty (Head k R (HHSemi.Cohom P i) ≃ₗ[Env k R] Head k R (HHSemi.Cohom P' i))

theorem SameLayer.head {hP : HHSemi.Presents P} {hP' : HHSemi.Presents P'} {i : ℤ}
    (e : SameLayer hP hP' i) : SameHead hP hP' i := by
  letI := cohomModule hP i
  letI := cohomModule hP' i
  obtain ⟨f⟩ := e
  exact ⟨Head.congr f⟩

set_option maxHeartbeats 1000000 in
include deep in
theorem cohom_of_extension (x : Frame M N q) (ex : ExtendsPair x) :
    SameLayer (HHSemi.presents_minimal P t (minUnary m) qi coords)
      (HHSemi.presents_minimal P' t' (minUnary n) qi' coords') (q+1) := by
  let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
  let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
  letI := Layer.envModule P t (minUnary m) q hP qi
  letI := Layer.envTower P t (minUnary m) qi q hP
  letI := Layer.envModule P' t' (minUnary n) q hP' qi'
  letI := Layer.envTower P' t' (minUnary n) qi' q hP'
  letI := cohomModule hP (q+1)
  letI := cohomModule hP' (q+1)
  let aM := Layer.source P t (minUnary m) qi q hP coords
  let aN := Layer.source P' t' (minUnary n) qi' q hP' coords'
  let a := cohomIso hP t m qi q
  let b := cohomIso hP' t' n qi' q
  obtain ⟨f⟩ := layer_of_extension aM aN m n deep x ex
  exact ⟨a.symm.trans (f.trans b)⟩

set_option maxHeartbeats 1400000 in
include deep fg fg' in
theorem matrix_of_cohomHead [IsNoetherianRing R] (x : Frame M N q)
    (heads : SameHead (HHSemi.presents_minimal P t (minUnary m) qi coords)
      (HHSemi.presents_minimal P' t' (minUnary n) qi' coords') (q+1))
    (i : Pair k R) (vm : Subsingleton (pairExt L i (-q+1)))
    (ve : Subsingleton (pairExt L' i (-q+1))) :
    Module.finrank k (pairLinear L' i (-q)) = Module.finrank k (pairLinear L i (-q)) := by
  let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
  let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
  letI := Layer.envModule P t (minUnary m) q hP qi
  letI := Layer.envTower P t (minUnary m) qi q hP
  letI := Layer.envModule P' t' (minUnary n) q hP' qi'
  letI := Layer.envTower P' t' (minUnary n) qi' q hP'
  letI := cohomModule hP (q+1)
  letI := cohomModule hP' (q+1)
  let aM := Layer.source P t (minUnary m) qi q hP coords
  let aN := Layer.source P' t' (minUnary n) qi' q hP' coords'
  let a := cohomIso hP t m qi q
  let b := cohomIso hP' t' n qi' q
  have fm := Layer.top_finite P t (minUnary m) qi aM hP deep fg
  have fn := Layer.top_finite P' t' (minUnary n) qi' aN hP' deep fg'
  letI := finite_pairLinear L hP fg (-q)
  letI := finite_pairLinear L' hP' fg' (-q)
  obtain ⟨e⟩ := heads
  have h := (Head.congr a).trans (e.trans (Head.congr b.symm))
  exact matrix_of_layerHead L L' t t' qi qi' m n deep aM aN fm fn x ⟨h⟩ i vm ve

#print axioms cohomIso
#print axioms SameLayer.head
#print axioms cohom_of_extension
#print axioms matrix_of_cohomHead
end HigherReconstruction.HHPrimitive

