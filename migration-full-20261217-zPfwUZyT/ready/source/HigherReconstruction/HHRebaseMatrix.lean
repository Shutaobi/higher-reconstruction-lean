import HigherReconstruction.HHRebaseIso
import HigherReconstruction.HHRebaseCohom
import HigherReconstruction.HHRebaseResolution

/-!
# The extension criterion with two H⁰ algebras

Only the first central coefficients are used. The second model is
module-finite over its own H⁰, and can have unrelated central data.
Every target pair in the comparison is pulled back along the inverse
of the uniquely prescribed H⁰ isomorphism.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (L₁ : Resolutions P₁) (L₂ : Resolutions P₂)
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite S
    ((HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords').Graded i))
  (roots : Block.RootCondition k)
  {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

variable {q : ℤ} (deep : q ≤ -2)
  (bound : ∀ i j, -q < j → Subsingleton (pairExt L₁ i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L₂ i j))

include qi qi' m n in
theorem allExt (x : Frame M (model φ N) q) (ex : Extends φ x) (i : Pair k R) (j : ℤ) :
    Nonempty (pairLinear L₂ (pair φ i) j ≃ₗ[k] pairLinear L₁ i j) := by
  obtain ⟨e⟩ := all_ext_of_extension L₁ (resolutions φ L₂) t (transition φ s)
    qi (quasi φ s qi') m n x ((extends_iff φ x).mp ex) i j
  exact ⟨(extEquiv φ L₂ i j).symm.trans e⟩

set_option maxHeartbeats 1000000 in
include qi qi' m n coords coords' fg fg' roots hI residue deep bound bound' in
theorem matrix (x : Frame M (model φ N) q) :
    Extends φ x ↔ ∀ i, Module.finrank k (pairLinear L₂ (pair φ i) (-q)) =
      Module.finrank k (pairLinear L₁ i (-q)) := by
  let h := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
  let p := HHSemi.presents_minimal (dg φ P₂) (transition φ s)
    (Cut.minUnary (M:=model φ N) n) (quasi φ s qi') (coordinates φ coords')
  have g : ∀ i : ℤ, i < 0 → Module.Finite R (p.Graded i) :=
    fun i hi => finite φ h p i (fg' i hi)
  rw [extends_iff]
  refine (extends_iff_matrix L₁ (resolutions φ L₂) t (transition φ s) qi (quasi φ s qi')
    m n deep coords (coordinates φ coords') fg g bound (extBound φ L₂ (-q) bound')
    roots I hI residue x).trans ?_
  exact forall_congr' fun i => by rw [extRank]

variable (d : ℤ) (hd : 2 ≤ d)
  (above : ∀ i j, d < j → Subsingleton (pairExt L₁ i j))
  (above' : ∀ i j, d < j → Subsingleton (pairExt L₂ i j))

set_option maxHeartbeats 1100000 in
include qi qi' m n coords coords' fg fg' roots hI residue hd above above' in
theorem stage_matrix
    (x : Iso φ (Cut.model M m (show 1-d ≤ -1 by omega))
      (Cut.model N n (show 1-d ≤ -1 by omega))) :
    Extends φ (frame φ m n (show 1-d ≤ -1 by omega) x) ↔
      ∀ i, Module.finrank k (pairLinear L₂ (pair φ i) d) =
        Module.finrank k (pairLinear L₁ i d) := by
  have e : -(1-d-1) = d := by omega
  have E := matrix φ L₁ L₂ t s qi qi' m n coords coords' fg fg' roots I hI residue
    (q:=1-d-1) (by omega) (by rw [e]; exact above) (by rw [e]; exact above')
    (frame φ m n (show 1-d ≤ -1 by omega) x)
  rwa [e] at E

end HigherReconstruction.HHPrimitive.Rebase
