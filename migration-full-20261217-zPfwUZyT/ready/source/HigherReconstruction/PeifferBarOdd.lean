import HigherReconstruction.PeifferBarForward
import HigherReconstruction.PeifferBarPromote

/-!
# Recovering the actual H⁻¹ coefficient equivalence of a fixed two-term isomorphism

The odd map is the restriction of the given unary component; neither its
invertibility nor its compatibility with the two actions is extra data.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open TwoTerm
open HigherReconstruction.HHPrimitive.Rebase
namespace Fixed
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {x : a.cycles} {y : b.cycles}
  {P : Chart k A M} {Q : Chart k B N} {φ : A ≃ₐ[k] B}
  (e : Iso φ (source P a x) (source Q b y))


def oddLinear : M →ₗ[k] N :=
  (LinearMap.snd k B N).comp ((Decode.first P Q e.f).comp (LinearMap.inr k A M))

theorem fst_exact (z : A × M) : (Decode.first P Q e.f z).1 = φ z.1 := by
  have h := LinearMap.congr_fun e.projection (P.ev.symm z)
  change (Decode.first P Q e.f z).1 = φ (P.ev (P.ev.symm z)).1 at h
  rwa [LinearEquiv.apply_symm_apply] at h

theorem even_exact (i : A) : (Decode.first P Q e.f (i,0)).2 = 0 := by
  have h : (LinearMap.snd k B N).comp
      ((Decode.first P Q e.f).comp (LinearMap.inl k A M)) = 0 := by
    apply P.e.ext
    intro j
    change (Decode.first P Q e.f (P.e j,0)).2 = 0
    rw [← P.elt_left,Decode.first_base]
    apply Q.pureEven
    intro t ht
    have eq : Q.g t = degree P.g [.inl j] := e.gr _ (by simp) t ht
    rw [eq]
    simp [degree,Chart.g]
  exact LinearMap.congr_fun h i

theorem first_pair (z : A × M) :
    Decode.first P Q e.f z = (φ z.1,oddLinear e z.2) := by
  apply Prod.ext (fst_exact e z)
  rw [show z = (z.1,(0:M)) + ((0:A),z.2) from by simp, map_add,Prod.snd_add,even_exact,zero_add]
  simp [oddLinear]

theorem unary_bij : Function.Bijective (unary e.f) := by
  have l : Function.LeftInverse (unary e.g) (unary e.f) := by
    intro z
    have h := LinearMap.congr_fun e.inv (letter z)
    rw [LinearMap.comp_apply,HHPrimitive.expand_letter,HHPrimitive.expand_letter,
      LinearMap.id_apply] at h
    exact HHPrimitive.read_letter_eq h
  have r : Function.RightInverse (unary e.g) (unary e.f) := by
    intro z
    have h := LinearMap.congr_fun e.inv' (letter z)
    rw [LinearMap.comp_apply,HHPrimitive.expand_letter,HHPrimitive.expand_letter,
      LinearMap.id_apply] at h
    exact HHPrimitive.read_letter_eq h
  exact ⟨l.injective,r.surjective⟩

theorem odd_bij : Function.Bijective (oddLinear e) := by
  have bij : Function.Bijective (Decode.first P Q e.f) :=
    Q.ev.bijective.comp ((unary_bij e).comp P.ev.symm.bijective)
  constructor
  · intro i j h
    have eq : Decode.first P Q e.f (0,i) = Decode.first P Q e.f (0,j) := by
      rw [first_pair,first_pair]
      exact Prod.ext rfl h
    exact congrArg Prod.snd (bij.1 eq)
  · intro n
    obtain ⟨z,h⟩ := bij.2 (0,n)
    rw [first_pair] at h
    exact ⟨z.2,congrArg Prod.snd h⟩

def oddEquiv : M ≃ₗ[k] N := LinearEquiv.ofBijective _ (odd_bij e)

theorem bars (w : List P.Idx) :
    Coeff.read Q Q (low b y) (expand (Coeff.raw P Q (Decode.coeff P Q e.f)) (word w)) =
      Coeff.read P Q (Decode.coeff P Q e.f) (insertionBar P.g (Coeff.raw P P (low a x)) (word w)) := by
  have eq : (insertionBar Q.g (Coeff.raw Q Q (low b y))).comp
      (expand (Coeff.raw P Q (Decode.coeff P Q e.f))) =
      (expand (Coeff.raw P Q (Decode.coeff P Q e.f))).comp
      (insertionBar P.g (Coeff.raw P P (low a x))) := by
    rw [Decode.expand_recover P Q _ e.gr]
    exact e.comm
  have ec := congrArg (fun L : Words k P.Idx →ₗ[k] Words k Q.Idx => corestrict.comp L) eq
  simp only [← LinearMap.comp_assoc,corestrict_insertion,corestrict_expand] at ec
  exact congrArg Q.ev (LinearMap.congr_fun ec (word w))


theorem binary_law (u v : A × M) :
    (low b y).b (Decode.first P Q e.f u) (Decode.first P Q e.f v) =
      Decode.first P Q e.f ((low a x).b u v) := by
  let F := Decode.first P Q e.f
  have h : (low b y).b.compl₁₂ F F = (low a x).b.compr₂ F := by
    apply (P.e.prod P.l).ext
    intro i
    apply (P.e.prod P.l).ext
    intro j
    have val (t : P.Idx) : (P.e.prod P.l) t = P.elt t := by
      rw [Chart.elt,Chart.ev,← (P.e.prod P.l).repr_self,LinearEquiv.symm_apply_apply]
    rw [val,val]
    have ih := bars e [i,j]
    rw [Coeff.expand₂,Coeff.insert₂] at ih
    have h₁ : (low a x).a = 0 := rfl
    have h₂ : (low b y).a = 0 := rfl
    simp only [h₁,h₂,LinearMap.zero_apply,map_zero,zero_add,add_zero] at ih
    exact ih
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

def unaryWitness : FixedPhi.CoefficientEquiv φ a.left a.right b.left b.right where
  e := (oddEquiv e).toAddEquiv
  left i m := by
    have h := congrArg Prod.snd (binary_law e (i,0) (0,m))
    change oddLinear e (a.L i m) = b.L (φ i) (oddLinear e m)
    simpa [first_pair,low_b,product_apply,twist_apply] using h.symm
  right m i := by
    have h := congrArg Prod.snd (binary_law e (0,m) (i,0))
    change oddLinear e (a.R m i) = b.R (oddLinear e m) (φ i)
    simpa [first_pair,low_b,product_apply,twist_apply] using h.symm

theorem linearWitness (r : k) (m : M) :
    (unaryWitness e).e (r • m) = r • (unaryWitness e).e m := map_smul (oddLinear e) r m

#print axioms first_pair
#print axioms unaryWitness
end Fixed
end HigherReconstruction.PeifferBar

