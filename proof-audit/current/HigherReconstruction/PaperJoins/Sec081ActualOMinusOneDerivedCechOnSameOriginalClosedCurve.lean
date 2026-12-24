import HigherReconstruction.PaperJoins.Sec081OriginalExceptionalPoneIsClosedInActualCentralSurface
import HigherReconstruction.PaperJoins.Sec081ActualOminusOneNativeSheafNonzeroAndGlobalSectionsVanish
import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import HigherReconstruction.D5GeoGenerator

/-! The outside derived Čech comparison is stated on the actual
i_* of this exact O(-1) line along one of the original closed
components in the actual central surface. It is NOT an input of
an abstract acyclic nonzero object. The two actual chart maps give
the degree-zero kernel and degree-one cokernel. We deduce their
vanishing from the checked Čech difference, and nonzero pushforward
from the native all-open reads and actual closed-immersion topology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedCentralCut
universe u v
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i^2 = -1) (r : Fin 4)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

local notation "Y" => publishedCompletedCentralSurface K c i hi
local notation "ι" => actualCentralOriginalExceptionalPone81 c i hi r

def actualCentralExceptionalPoneMinusOnePush81 (L : (markedP1 K).Modules) : (Y).Modules :=
  (nativeSameFActualModuleDirectImageFunctor ι).obj L

theorem actualCentralExceptionalPoneMinusOnePush_nonzero81
    (closedPB : NativeClosedScalarPullback81.{u})
    (L : (markedP1 K).Modules) (F : ActualMarkedP1MinusOneFrames81 K L) :
    ¬ IsZero (actualCentralExceptionalPoneMinusOnePush81 c i hi r L) := by
  intro hz
  let P := nativeSameFActualModuleDirectImageFunctor ι
  have closed := actualCentralOriginalExceptionalPone_isClosed81 c i hi r closedPB
  letI : IsOpenImmersion (lineInclude K false) := lineInclude_isOpen K false
  let W₀ : (markedP1 K).Opens := (lineInclude K false).opensRange
  obtain ⟨w,hw,eq⟩ := closed.1.isInducing.isOpen_iff.mp W₀.2
  let W : (Y).Opens := ⟨w,hw⟩
  have hW : ι ⁻¹ᵁ W=W₀ := SetLike.coe_injective eq
  have same : P.map (𝟙 L)=P.map (0:L⟶L) := by
    rw [P.map_id,P.map_zero]
    exact hz.eq_of_src _ _
  have kill : ∀ x : chartSections (ι ⁻¹ᵁ W) L, x=0 := by
    intro x
    have e := congrArg (fun f : P.obj L⟶P.obj L => (f.val.app (op W)).hom x) same
    have e' :
        (((nativeSameFActualModuleDirectImageFunctor ι).map (𝟙 L)).val.app (op W)).hom x =
          (((nativeSameFActualModuleDirectImageFunctor ι).map (0 : L⟶L)).val.app (op W)).hom x := e
    rw [nativeSameFActualModuleDirectImageFunctor_map_app,
      nativeSameFActualModuleDirectImageFunctor_map_app] at e'
    exact e'
  rw [hW] at kill
  have nonzero : (1 : LineAffineRing K)=0 := by
    have h := congrArg F.left (kill (F.left.symm (1 : LineAffineRing K)))
    simpa only [F.left.apply_symm_apply,F.left.map_zero] using h
  exact (actualMarkedP1OminusOneLocalFrameNonzero81 K).1 nonzero

/- The two explicit native Čech cohomology types. The equivalence
relation is precisely difference by the image of the actual Čech map. -/
omit [CharZero K] in
private theorem actualMinusOneCechAdd81
    (x y : LineAffineRing K×LineAffineRing K) :
    actualMarkedP1OminusOneCech81 K (x+y)=actualMarkedP1OminusOneCech81 K x+actualMarkedP1OminusOneCech81 K y := by
  change lineCommonRead K (x.1+y.1)-lineCommonInv K*lineOtherRead K (x.2+y.2) = _
  rw [actualMarkedP1OminusOneCech81,actualMarkedP1OminusOneCech81,map_add,map_add,mul_add]
  abel

omit [CharZero K] in
private theorem actualMinusOneCechZero81 :
    actualMarkedP1OminusOneCech81 K 0=0 := by simp [actualMarkedP1OminusOneCech81]

omit [CharZero K] in
private theorem actualMinusOneCechNeg81 (x : LineAffineRing K×LineAffineRing K) :
    actualMarkedP1OminusOneCech81 K (-x)= -actualMarkedP1OminusOneCech81 K x := by
  change lineCommonRead K (-x.1)-lineCommonInv K*lineOtherRead K (-x.2)=
    -(lineCommonRead K x.1-lineCommonInv K*lineOtherRead K x.2)
  rw [map_neg,map_neg]
  ring

def actualMarkedPoneMinusOneH0_81 (K : Type u) [Field K] :=
  {x : LineAffineRing K×LineAffineRing K // actualMarkedP1OminusOneCech81 K x=0}

def actualMarkedPoneMinusOneCokernelRel81 (K : Type u) [Field K] : Setoid (LineCommonRing K) where
  r x y := ∃ z, actualMarkedP1OminusOneCech81 K z=x-y
  iseqv :=
    ⟨fun x => ⟨0,by rw [actualMinusOneCechZero81,sub_self]⟩,
      fun {x y} ⟨z,h⟩ => ⟨-z,by rw [actualMinusOneCechNeg81,h]; abel⟩,
      fun {x y z} ⟨a,ha⟩ ⟨b,hb⟩ => ⟨a+b,by rw [actualMinusOneCechAdd81,ha,hb]; abel⟩⟩

abbrev actualMarkedPoneMinusOneH1_81 (K : Type u) [Field K] :=
  Quotient (actualMarkedPoneMinusOneCokernelRel81 K)

omit [CharZero K] in
private theorem actualMarkedPoneMinusOneH0_subsingleton81 :
    Subsingleton (actualMarkedPoneMinusOneH0_81 K) :=
  ⟨fun x y => Subtype.ext ((actualMarkedP1OminusOneCechBijective81 K).injective
    (x.property.trans y.property.symm))⟩

omit [CharZero K] in
private theorem actualMarkedPoneMinusOneH1_subsingleton81 :
    Subsingleton (actualMarkedPoneMinusOneH1_81 K) := by
  refine ⟨?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact Quotient.sound ((actualMarkedP1OminusOneCechBijective81 K).surjective (a-b))

/-- External standard affine Čech and closed-immersion pushforward
comparison, on this SAME geometric line and SAME derived category.
The higher/negative degree target is the zero cochain group because
there are just two affine charts and one affine overlap. The 0 and 1
terms are the actual cohomology types, NOT assumed zero. -/
structure ActualCentralExceptionalPoneMinusOneDerivedCech81
    {D : Type v} [Category D] (embed : (Y).Modules⥤D) (S : ℤ→D⥤D)
    (L : (markedP1 K).Modules) (frames : ActualMarkedP1MinusOneFrames81 K L) where
  degreeZero : (embed.obj (nativeStructureModule Y) ⟶
    (S 0).obj (embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L))) ≃ actualMarkedPoneMinusOneH0_81 K
  degreeOne : (embed.obj (nativeStructureModule Y) ⟶
    (S 1).obj (embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L))) ≃ actualMarkedPoneMinusOneH1_81 K
  other : ∀ n : ℤ, n≠0 → n≠1 →
    (embed.obj (nativeStructureModule Y) ⟶
      (S n).obj (embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L))) ≃ PUnit

theorem actualCentralExceptionalPoneMinusOnePush_derivedAcyclic81
    {D : Type v} [Category D] (embed : (Y).Modules⥤D) (S : ℤ→D⥤D)
    (L : (markedP1 K).Modules) (frames : ActualMarkedP1MinusOneFrames81 K L)
    (compare : ActualCentralExceptionalPoneMinusOneDerivedCech81 c i hi r embed S L frames) :
    ∀ n : ℤ, Subsingleton (embed.obj (nativeStructureModule Y) ⟶
      (S n).obj (embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L))) := by
  intro n
  by_cases h0 : n=0
  · subst n
    exact (Equiv.subsingleton_congr compare.degreeZero).mpr (actualMarkedPoneMinusOneH0_subsingleton81 (K:=K))
  · by_cases h1 : n=1
    · subst n
      exact (Equiv.subsingleton_congr compare.degreeOne).mpr (actualMarkedPoneMinusOneH1_subsingleton81 (K:=K))
    · exact (Equiv.subsingleton_congr (compare.other n h0 h1)).mpr inferInstance

theorem actualCentralExceptionalPoneMinusOnePush_derivedNonzero81
    {D : Type v} [Category D] (embed : (Y).Modules⥤D) [embed.ReflectsIsomorphisms]
    (closedPB : NativeClosedScalarPullback81.{u})
    (L : (markedP1 K).Modules) (F : ActualMarkedP1MinusOneFrames81 K L) :
    ¬ IsZero (embed.obj (actualCentralExceptionalPoneMinusOnePush81 c i hi r L)) := by
  intro h
  exact actualCentralExceptionalPoneMinusOnePush_nonzero81 c i hi r closedPB L F (Generation.reflects embed h)

#print axioms actualCentralExceptionalPoneMinusOnePush_nonzero81
#print axioms actualCentralExceptionalPoneMinusOnePush_derivedAcyclic81
#print axioms actualCentralExceptionalPoneMinusOnePush_derivedNonzero81
end HigherReconstruction.D5ActualAffine
end
