import HigherReconstruction.HHBarLiftArrow
import HigherReconstruction.HHBarStageDetermination

/-!
# §4: a strict stage quasi-isomorphism determines a nonempty class of comparisons

Here the only comparison input is the dg map on the actual good quotient.
The Taylor map a, its unary bijectivity and coefficient isomorphism are no
longer inputs. Every comparison fitting a normalized gauge square has the
same unary term, and extendability of any one is equivalent to that of all.
The extension statement is about an A∞ isomorphism on the chosen minimal
models with an exact square of projections. It does not assert existence
of a strict lift of F to the full dg algebras.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open HigherReconstruction.HHBarMap.DGSide
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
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

variable (d : ℤ) (hd : 2 ≤ d)
  (above : ∀ i j, d < j → Subsingleton (pairExt L₁ i j))
  (above' : ∀ i j, d < j → Subsingleton (pairExt L₂ i j))



variable (F : StrictDG (P₁.truncW (2-d)) (P₁.truncD (2-d))
    (P₂.truncW (2-d)) (P₂.truncD (2-d)))
  (hf : F.QuasiIso)



abbrev InputArrow (M : Model k A R) (N : Model k B S)
    (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (d : ℤ) (hd : 2 ≤ d) :=
  Arrow (Cut.model M m (suspendedCutoff d hd)) (Cut.model N n (suspendedCutoff d hd))

def Represented (a : InputArrow M N m n d hd) : Prop :=
  a.f [] = 0 ∧ GaugeSquare F (Cut.model M m (suspendedCutoff d hd))
    (P₁.windowTaylor t (inputWindow M m d hd)) (P₂.windowTaylor s (inputWindow N n d hd)) a.f

include qi qi' in
theorem representable :
    ∃ a : InputArrow M N m n d hd, Represented t s m n d hd F a := by
  obtain ⟨a,z,_,sq⟩ := stage_comparison (dgCutoff d hd) F
    (input_model t qi m d hd P₁) (input_model s qi' n d hd P₂)
  exact ⟨a,z,sq⟩

set_option maxHeartbeats 750000 in
include qi qi' in
theorem represented_agrees (a : InputArrow M N m n d hd) (r : Represented t s m n d hd F a) :
    AgreesUnary F (P₁.windowUnary t (inputWindow M m d hd))
      (P₂.windowUnary s (inputWindow N n d hd)) a.f := by
  obtain ⟨z,H,zh,gh,kh,e⟩ := r
  have u := input_model t qi m d hd P₁
  have v := input_model s qi' n d hd P₂
  let b : Lift.Candidate P₂ (2-d) (Cut.model M m (suspendedCutoff d hd))
      (Cut.model N n (suspendedCutoff d hd)) := ⟨a.f,H,z,a.grade,a.strict,zh,gh,kh⟩
  intro i
  have he := b.first u.1 (push_twist (dgCutoff d hd) F u) v e i
  have hu := u.2.2.2.2.2.2.2.2.1 (Finsupp.single i 1)
  rw [letter_single,one_smul] at hu
  rw [LinearMap.comp_apply,hu] at he
  exact ⟨_,he⟩

set_option maxHeartbeats 850000 in
include qi qi' coords coords' hf in
theorem represented_unary (a b : InputArrow M N m n d hd)
    (r : Represented t s m n d hd F a) (r' : Represented t s m n d hd F b) :
    unary a.f = unary b.f := by
  have eq := agreesUnary_iff (dgCutoff d hd) F hf
    (presented_full t (Cut.minUnary m) qi coords P₁)
    (presented_full s (Cut.minUnary n) qi' coords' P₂)
    (input_model t qi m d hd P₁) (input_model s qi' n d hd P₂)
  exact ((eq a.f).mp (represented_agrees t s qi qi' m n d hd F a r)).trans
    ((eq b.f).mp (represented_agrees t s qi qi' m n d hd F b r')).symm

set_option maxHeartbeats 1650000 in
include qi qi' m n coords coords' fg fg' roots hI residue hd above above' hf in
theorem strict_postnikov :
    let φ := strictLabel t s qi qi' m n coords coords' d hd F hf
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    let h := suspendedCutoff d hd
    let rep := Represented t s m n d hd F
    (∃ a, rep a) ∧
    (∀ a, rep a → Function.Bijective (unary a.f) ∧
      Realizes φ (Cut.model M m h) (Cut.model N n h) a.f ∧
      (Extension φ m n h a ↔ matrices φ L₁ L₂ d)) ∧
    (matrices φ L₁ L₂ d ↔ heads φ h₁ h₂ (1-d)) ∧
    (layers φ h₁ h₂ (1-d) ↔ matrices φ L₁ L₂ d) ∧
    ((∃ a, rep a ∧ Extension φ m n h a) ↔ matrices φ L₁ L₂ d) ∧
    ((∀ a, rep a → Extension φ m n h a) ↔ matrices φ L₁ L₂ d) := by
  intro φ h₁ h₂ h rep
  obtain ⟨a₀,r₀⟩ := representable t s qi qi' m n d hd F
  have each (a : InputArrow M N m n d hd) (r : rep a) :=
    determination_strict L₁ L₂ t s qi qi' m n coords coords' fg fg' roots I hI residue
      d hd above above' F hf a r.1 (represented_agrees t s qi qi' m n d hd F a r)
  obtain ⟨_,_,e₀,mh,_,le⟩ := each a₀ r₀
  have eq (a : InputArrow M N m n d hd) (r : rep a) : Extension φ m n h a ↔ matrices φ L₁ L₂ d :=
    (each a r).2.2.1
  exact ⟨⟨a₀,r₀⟩,fun a r => ⟨(each a r).1,(each a r).2.1,eq a r⟩,mh,le.trans e₀,
    ⟨fun ⟨a,r,p⟩ => (eq a r).mp p,fun e => ⟨a₀,r₀,e₀.mpr e⟩⟩,
    ⟨fun e => e₀.mp (e a₀ r₀),fun e a r => (eq a r).mpr e⟩⟩

#print axioms representable
#print axioms represented_agrees
#print axioms represented_unary
#print axioms strict_postnikov
end HigherReconstruction.HHPrimitive.Rebase
