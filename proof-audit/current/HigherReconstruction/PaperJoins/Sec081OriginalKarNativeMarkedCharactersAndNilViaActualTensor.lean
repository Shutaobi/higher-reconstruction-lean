import HigherReconstruction.PaperJoins.Sec081OriginalSixCharactersAgreeOnActualOldKarCentre
import HigherReconstruction.PaperJoins.Sec081OriginalCentralGammaFromIndependentMarkedEnd
import HigherReconstruction.PaperJoins.Sec081OriginalClosedFibreCharactersFromActualSameCentralTensor

/-! Complete the actual zero-Cartan marks, generated algebra and 25th
power radical bound from universal original End(U), its native tensor
comparison, and the nonzero actual deletion. No provided χ or nil. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open scoped TensorProduct
open HigherReconstruction.BalancedModel
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

variable {K B A D : Type u} [Field K] [CommRing B] [Ring A] [Ring D]
  [Algebra B A] [Algebra K D] {b : Weyl.Vec B}

/-- Apply the SAME ring map to the entire literal extended diagram.
Only the old base parameters must vanish; no nilpotence or generation
is assumed about the target. -/
def nativeClosedDiagramUnderRingMap81 (T : Extended b A) (f : A→+*D)
    (origin : ∀ j, f (algebraMap B A (b j))=0) :
    Extended (fun _ => (0:K)) D where
  E j := f (T.E j)
  X a := f (T.X a)
  U := f T.U
  Z := f T.Z
  ortho j k := by
    by_cases same : j=k
    · simpa only [map_mul,if_pos same] using congrArg f (T.ortho j k)
    · simpa only [map_mul,if_neg same,map_zero] using congrArg f (T.ortho j k)
  source a := by simpa only [map_mul] using congrArg f (T.source a)
  target a := by simpa only [map_mul] using congrArg f (T.target a)
  sourceU := by simpa only [map_mul] using congrArg f T.sourceU
  targetU := by simpa only [map_mul] using congrArg f T.targetU
  sourceZ := by simpa only [map_mul] using congrArg f T.sourceZ
  targetZ := by simpa only [map_mul] using congrArg f T.targetZ
  extra := by simpa [Algebra.smul_def,map_mul,map_neg,map_add,origin] using congrArg f T.extra
  first := by simpa [Algebra.smul_def,map_mul,map_sub,origin] using congrArg f T.first
  second := by simpa [Algebra.smul_def,map_mul,map_sub,origin] using congrArg f T.second
  fork := by simpa [Algebra.smul_def,map_mul,map_sub,map_add,origin] using congrArg f T.fork
  pos := by simpa [Algebra.smul_def,map_mul,map_neg,map_sub,origin] using congrArg f T.pos
  neg := by simpa [Algebra.smul_def,map_mul,map_neg,map_add,origin] using congrArg f T.neg
  one := by simpa only [map_add,map_one] using congrArg f T.one

variable {Γ : Type u} [Ring Γ] [Algebra B Γ] [Algebra B K]
variable (T : Extended (b : Weyl.Vec B) Γ)
variable (origin : ∀ j, algebraMap B K (b j)=0)

def nativeZeroCartanFromOriginalUniversal81 :
    Extended (fun _ => (0:K)) (K⊗[B]Γ) :=
  nativeClosedDiagramUnderRingMap81 T
    (Algebra.TensorProduct.includeRight : Γ→ₐ[B] K⊗[B]Γ).toRingHom
    (fun z => by
      change (Algebra.TensorProduct.includeRight : Γ→ₐ[B]K⊗[B]Γ)
        (algebraMap B Γ (b z))=0
      rw [AlgHom.commutes,IsScalarTower.algebraMap_apply B K (K⊗[B]Γ),origin,map_zero])

/-- Initiality of the original six-vertex presentation really implies
generation after the non-flat Cartan specialization. We do not assume
that all elements of the completed End are finite sums of marked words. -/
theorem nativeOriginalUniversalGeneratesOwnZeroCartan81 (univ : Universal T) :
    Algebra.adjoin K (originalZeroCartanKarGenerators81 (nativeZeroCartanFromOriginalUniversal81 T origin))=⊤ := by
  let C := K⊗[B]Γ
  let H := nativeZeroCartanFromOriginalUniversal81 T origin
  let ι : Γ→ₐ[B]C := Algebra.TensorProduct.includeRight
  let G := Algebra.adjoin K (originalZeroCartanKarGenerators81 H)
  have gen (j : Option Moment.V) : ι (T.E j)∈G :=
    Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)
  have arr (a : Edge) : ι (T.X a)∈G :=
    Algebra.subset_adjoin (Or.inr ⟨.inr a,rfl⟩)
  have out : ι T.U∈G := Algebra.subset_adjoin (Or.inr ⟨.inl false,rfl⟩)
  have back : ι T.Z∈G := Algebra.subset_adjoin (Or.inr ⟨.inl true,rfl⟩)
  let P : Subalgebra B Γ :=
    { carrier := {x | ι x∈G}
      add_mem' := by
        intro x y hx hy
        change ι (x+y)∈G
        rw [map_add]; exact G.add_mem hx hy
      mul_mem' := by
        intro x y hx hy
        change ι (x*y)∈G
        rw [map_mul]; exact G.mul_mem hx hy
      zero_mem' := by change ι 0∈G; rw [map_zero]; exact G.zero_mem
      one_mem' := by change ι 1∈G; rw [map_one]; exact G.one_mem
      algebraMap_mem' := fun r => by
        change ι (algebraMap B Γ r)∈G
        rw [ι.commutes,IsScalarTower.algebraMap_apply B K C]
        exact G.algebraMap_mem _ }
  let TP : Extended (b : Weyl.Vec B) P :=
    { E := fun j => ⟨T.E j,gen j⟩
      X := fun a => ⟨T.X a,arr a⟩
      U := ⟨T.U,out⟩
      Z := ⟨T.Z,back⟩
      ortho := by
        intro j k
        apply Subtype.ext
        by_cases h : j=k
        · simpa only [if_pos h] using T.ortho j k
        · simpa only [if_neg h] using T.ortho j k
      source := fun a => Subtype.ext (T.source a)
      target := fun a => Subtype.ext (T.target a)
      sourceU := Subtype.ext T.sourceU
      targetU := Subtype.ext T.targetU
      sourceZ := Subtype.ext T.sourceZ
      targetZ := Subtype.ext T.targetZ
      extra := Subtype.ext T.extra
      first := Subtype.ext T.first
      second := Subtype.ext T.second
      fork := Subtype.ext T.fork
      pos := Subtype.ext T.pos
      neg := Subtype.ext T.neg
      one := Subtype.ext T.one }
  obtain ⟨f,hf,_⟩ := univ TP
  obtain ⟨g,_,unique⟩ := univ T
  have raw : P.val.comp f=AlgHom.id B Γ := by
    have h₁ := unique (P.val.comp f)
      ⟨fun j => congrArg Subtype.val (hf.1 j),fun a => congrArg Subtype.val (hf.2.1 a),
        congrArg Subtype.val hf.2.2.1,congrArg Subtype.val hf.2.2.2⟩
    exact h₁.trans (unique (AlgHom.id B Γ) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩).symm
  have old (a : Γ) : ι a∈G := by
    have read : (f a : Γ)=a := DFunLike.congr_fun raw a
    exact read ▸ (f a).property
  have all (x : C) : x∈G := by
    induction x using TensorProduct.induction_on with
    | zero => exact G.zero_mem
    | tmul k a =>
      have term : k⊗ₜ[B]a=(algebraMap K C k)*ι a := by
        change _=(k⊗ₜ[B](1:Γ))*((1:K)⊗ₜ[B]a)
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [term]
      exact G.mul_mem (G.algebraMap_mem k) (old a)
    | add x y hx hy => exact G.add_mem hx hy
  exact top_unique (fun x _ => all x)

variable {C F : Type u} [Ring C] [Algebra K C] [Ring F] [Algebra K F]
variable (H : Extended (fun _ => (0:K)) C) (q : C→ₐ[K]F)
def nativeClosedDiagramUnderAlgMap81 : Extended (fun _ => (0:K)) F :=
  nativeClosedDiagramUnderRingMap81 H q.toRingHom (fun _ => by simp)

theorem nativeSurjectiveOriginalDiagramKeepsGeneration81
    (gen : Algebra.adjoin K (originalZeroCartanKarGenerators81 H)=⊤) (onto : Function.Surjective q) :
    Algebra.adjoin K (originalZeroCartanKarGenerators81 (nativeClosedDiagramUnderAlgMap81 H q))=⊤ := by
  let H' := nativeClosedDiagramUnderAlgMap81 H q
  let G := Algebra.adjoin K (originalZeroCartanKarGenerators81 H')
  have sub : Algebra.adjoin K (originalZeroCartanKarGenerators81 H) ≤ G.comap q := by
    apply Algebra.adjoin_le
    rintro x (⟨v,rfl⟩|⟨a,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨v,rfl⟩)
    · rcases a with b|e
      · cases b
        · exact Algebra.subset_adjoin (Or.inr ⟨.inl false,rfl⟩)
        · exact Algebra.subset_adjoin (Or.inr ⟨.inl true,rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨.inr e,rfl⟩)
  rw [gen] at sub
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := onto y
  exact sub (show x∈(⊤ : Subalgebra K C) from trivial)

#print axioms nativeOriginalUniversalGeneratesOwnZeroCartan81
#print axioms nativeSurjectiveOriginalDiagramKeepsGeneration81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.D5ActualAffine IsLocalRing Moment Moment.Transfer Moment.Transfer.Extending
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open scoped TensorProduct
universe u

variable {K R D N : Type u} [Field K] [CommRing R] [IsLocalRing R] [Ring D]
  [Algebra K R] [Algebra R D] [Algebra K D] [IsScalarTower K R D]
  [AddCommGroup N] [Module R N]

/-- The actual free closed corner is scalar. The mark is the existing
rank-one free O projector under the actual Γ comparison; there is no
matrix-coordinate choice or conjectured form of the rest of the End. -/
theorem nativeSameRankOneClosedCornerIsScalar81
    (res : R→ₐ[K] K) (E : D) (φ : D≃ₐ[R]Module.End R N)
    (l : N→ₗ[R]R) (v : N)
    (mark : φ E=originalMarkedRankOneOp81 l v) :
    ∀ d : NativeSameCompletedClosedFibre81 R D, ∃ k : K,
      (Ideal.Quotient.mk _ E)*d*(Ideal.Quotient.mk _ E) =
        algebraMap K (NativeSameCompletedClosedFibre81 R D) k*(Ideal.Quotient.mk _ E) := by
  intro x
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective x
  let r := l (φ d v)
  have hd : E*d*E=algebraMap R D r*E := by
    apply φ.injective
    rw [map_mul,map_mul,map_mul,φ.commutes,mark]
    apply LinearMap.ext; intro n
    change l (φ d (l n • v)) • v=(r • (l n • v))
    rw [(φ d).map_smul,l.map_smul,smul_eq_mul,smul_smul,mul_comm (l n) r]
  let p := Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D)
  refine ⟨res r,?_⟩
  change p E*p d*p E=_
  rw [←map_mul,←map_mul,hd,map_mul,nativeSameCompletedClosedScalarsRead81 res]

variable {S Γ : Type u} [CommRing S] [Ring Γ] [Algebra S R] [Algebra S Γ]
  [Algebra (Cartan K) K] [Algebra (Cartan K) Γ]

/-- Final actual character/nil computation, before substituting the
original geometric comparison. The scalar read is on Cartan constants
only and the free mark is that of the same natural algebra comparison. -/
theorem nativeCompleteOldCartanCharactersAndNilFromDeletion81
    (e : R⊗[S]Γ ≃ₐ[R]D) (res : R→ₐ[K]K)
    (T : Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Γ) (univ : Universal T)
    (origin : ∀ j : Fin 5, algebraMap (Cartan K) K (MvPolynomial.X j)=0)
    (originRead : ∀ b : Cartan K, Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D)
        (e ((1:R)⊗ₜ[S](algebraMap (Cartan K) Γ b))) =
      algebraMap K (NativeSameCompletedClosedFibre81 R D) (algebraMap (Cartan K) K b))
    {Q : Type u} [Ring Q] [Nontrivial Q] [Algebra K Q]
    (del : NativeSameCompletedClosedFibre81 R D→ₐ[K]Q)
    (free : del (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D) (e ((1:R)⊗ₜ[S]T.E none)))=0)
    (φ : D≃ₐ[R]Module.End R N) (l : N→ₗ[R]R) (v : N) (_lv : l v=1)
    (mark : φ (e ((1:R)⊗ₜ[S]T.E none))=originalMarkedRankOneOp81 l v) :
    ∃ θ : Option Moment.V→NativeSameCompletedClosedFibre81 R D→ₐ[K]K,
      (∀ j k, θ j (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D) (e ((1:R)⊗ₜ[S]T.E k))) =
        if k=j then 1 else 0) ∧ ∀ d, (∀ j,θ j d=0)→ d^25=0 := by
  let H := nativeZeroCartanFromOriginalUniversal81 T origin
  let q := nativeOriginalCartanToSameCompletedClosedFibre81 e originRead
  let H' := nativeClosedDiagramUnderAlgMap81 H q
  have gen := nativeOriginalUniversalGeneratesOwnZeroCartan81 T origin univ
  obtain ⟨χ,hE,hX,hcentre⟩ := originalSixClosedKarCharactersHaveOneCommonCentre81 T univ origin
  have marks (j k : Option Moment.V) : χ j (H.E k)=if k=j then 1 else 0 := hE j k
  have arrows (j : Option Moment.V) (a : Sum Bool Edge) : χ j (originalClosedKarLetter81 H a)=0 := by
    rcases a with b|a
    · cases b
      · exact hX j (.inl false)
      · exact hX j (.inl true)
    · exact hX j (.inr a)
  have qE (j : Option Moment.V) : q (H.E j)=Ideal.Quotient.mk _ (e ((1:R)⊗ₜ[S]T.E j)) :=
    nativeOriginalCartanToSameCompletedClosedFibre_reads81 e originRead (T.E j)
  have hfree : del (q (H.E none))=0 := (congrArg del (qE none)).trans free
  obtain ⟨θ,read⟩ := originalSameCompletedClosedCharactersFromNonzeroDeletion81
    e res originRead H gen χ marks arrows hcentre del hfree
  have onto := nativeOriginalCartanToSameCompletedClosedFibre_surjective81 e res originRead
  have gen' := nativeSurjectiveOriginalDiagramKeepsGeneration81 H q gen onto
  have mark' (j k : Option Moment.V) : θ j (H'.E k)=if k=j then 1 else 0 := (read j (H.E k)).trans (marks j k)
  have arr' (j : Option Moment.V) (a : Sum Bool Edge) : θ j (originalClosedKarLetter81 H' a)=0 := by
    rcases a with h|a
    · cases h
      · exact (read j H.U).trans (arrows j (.inl false))
      · exact (read j H.Z).trans (arrows j (.inl true))
    · exact (read j (H.X a)).trans (arrows j (.inr a))
  have scalar : ∀ d,∃ k : K,H'.E none*d*H'.E none=
      algebraMap K (NativeSameCompletedClosedFibre81 R D) k*H'.E none := by
    change ∀ d,∃ k : K,q (H.E none)*d*q (H.E none)=
      algebraMap K (NativeSameCompletedClosedFibre81 R D) k*q (H.E none)
    simp only [qE]
    exact nativeSameRankOneClosedCornerIsScalar81 res _ φ l v mark
  refine ⟨θ,fun j k => (congrArg (θ j) (qE k).symm).trans (mark' j k),?_⟩
  intro d hd
  exact originalOldKarJointKernelFromPathExpansion81 H' θ mark' arr' scalar
    (originalExactSixVertexPlusPositiveWordExpansion81 H' gen') d hd

#print axioms nativeSameRankOneClosedCornerIsScalar81
#print axioms nativeCompleteOldCartanCharactersAndNilFromDeletion81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
