import HigherReconstruction.PaperJoins.Sec081AllOriginalCharacterCentralReadsOfNonzeroClosedDeletedFibre
import HigherReconstruction.PaperJoins.Sec081OriginalClosedScalarRingEquivOnTimeCut

/-! No independent closed marks on D. Here L is the actual old End,
B the original Cartan, S the old Ambient centre, R the true completed
central ring, and D the actual central End from its checked tensor
comparison. The native quotient is D/m_R D, never End(k⊗ΓV).
A given nonzero actual deleted quotient of that fibre forces the old
characters to respect the complete local centre. Their unique descents
are constructed by the very same tensor comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open IsLocalRing
open scoped TensorProduct
open Moment Moment.Transfer Moment.Transfer.Extending
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000

variable {K B S R L D : Type u} [Field K] [CommRing B] [CommRing S] [CommRing R]
  [IsLocalRing R] [Ring L] [Ring D] [Algebra B K] [Algebra B L]
  [Algebra S R] [Algebra S L] [Algebra K R] [Algebra R D] [Algebra K D]
  [IsScalarTower K R D]
abbrev NativeSameCompletedClosedFibre81 (R D : Type u) [CommRing R] [IsLocalRing R]
    [Ring D] [Algebra R D] := D ⧸ originalAlgebraClosedScalarIdeal81 R D

variable (e : R ⊗[S] L ≃ₐ[R] D) (res : R →ₐ[K] K)
def nativeCompletedOriginalPureRingMap81 : L →+* NativeSameCompletedClosedFibre81 R D :=
  (Ideal.Quotient.mk _).comp (e.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight : L →ₐ[S] R⊗[S]L).toRingHom)

include res in
theorem nativeSameCompletedClosedScalarsRead81 (r : R) :
    (Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D)) (algebraMap R D r) =
      algebraMap K (NativeSameCompletedClosedFibre81 R D) (res r) := by
  let J := originalAlgebraClosedScalarIdeal81 R D
  let π := Ideal.Quotient.mk J
  have onto : Function.Surjective res := fun k => ⟨algebraMap K R k,res.commutes k⟩
  have ker : RingHom.ker res.toRingHom = maximalIdeal R :=
    IsLocalRing.ker_eq_maximalIdeal res.toRingHom onto
  have diff : r-algebraMap K R (res r) ∈ maximalIdeal R := by
    rw [←ker,RingHom.mem_ker,map_sub]
    change res r-res (algebraMap K R (res r))=0
    rw [res.commutes]
    exact sub_self _
  have ideal : algebraMap R D (r-algebraMap K R (res r)) ∈ J := by
    change algebraMap R D (r-algebraMap K R (res r)) ∈ maximalIdeal R • (⊤ : Submodule R D)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem_smul diff (show (1:D)∈(⊤ : Submodule R D) from trivial)
  have hz : π (algebraMap R D (r-algebraMap K R (res r)))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ideal
  rw [map_sub,map_sub,sub_eq_zero,←IsScalarTower.algebraMap_apply K R D] at hz
  exact hz.trans ((Ideal.Quotient.mkₐ K J).commutes _)

include res in
theorem nativeCompletedOriginalPureScalarsRead81 (s : S) :
    nativeCompletedOriginalPureRingMap81 e (algebraMap S L s) =
      algebraMap K (NativeSameCompletedClosedFibre81 R D) (res (algebraMap S R s)) := by
  let ι : L→ₐ[S]R⊗[S]L := Algebra.TensorProduct.includeRight
  change Ideal.Quotient.mk _ (e (ι (algebraMap S L s))) = _
  rw [ι.commutes,IsScalarTower.algebraMap_apply S R (R⊗[S]L),e.commutes]
  exact nativeSameCompletedClosedScalarsRead81 res _

/- B's origin map is a *scalar identity* in the literal completed quotient,
which in the geometric application follows from the named time-cut.
No condition is imposed on the noncentral old arrows. -/
variable (originRead : ∀ b : B, nativeCompletedOriginalPureRingMap81 e (algebraMap B L b) =
    algebraMap K (NativeSameCompletedClosedFibre81 R D) (algebraMap B K b))

def nativeOriginalCartanToSameCompletedClosedFibre81 : (K⊗[B]L) →ₐ[K] NativeSameCompletedClosedFibre81 R D := by
  let F := NativeSameCompletedClosedFibre81 R D
  letI : Algebra B F := Algebra.compHom F (algebraMap B K)
  letI : IsScalarTower B K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : L →ₐ[B] F := { nativeCompletedOriginalPureRingMap81 e with commutes' := originRead }
  exact Algebra.TensorProduct.lift (Algebra.ofId K F) g (fun k a => Algebra.commutes k (g a))

omit [Algebra K R] [IsScalarTower K R D] in
theorem nativeOriginalCartanToSameCompletedClosedFibre_reads81 (a : L) :
    nativeOriginalCartanToSameCompletedClosedFibre81 e originRead ((1:K)⊗ₜ[B]a) =
      nativeCompletedOriginalPureRingMap81 e a := by
  change algebraMap K (NativeSameCompletedClosedFibre81 R D) 1 * nativeCompletedOriginalPureRingMap81 e a = _
  rw [map_one,one_mul]

include res in
theorem nativeOriginalCartanToSameCompletedClosedFibre_surjective81 :
    Function.Surjective (nativeOriginalCartanToSameCompletedClosedFibre81 e originRead) := by
  let F := NativeSameCompletedClosedFibre81 R D
  let π := Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 R D)
  let q := nativeOriginalCartanToSameCompletedClosedFibre81 e originRead
  have pure (r : R) (x : L) : q ((res r)⊗ₜ[B]x)=π (e (r⊗ₜ[S]x)) := by
    have same : r⊗ₜ[S]x=(r⊗ₜ[S](1:L))*((1:R)⊗ₜ[S]x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    have same' : (res r)⊗ₜ[B]x=((res r)⊗ₜ[B](1:L))*((1:K)⊗ₜ[B]x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [same',map_mul]
    change q (algebraMap K (K⊗[B]L) (res r))*q ((1:K)⊗ₜ[B]x)=π (e (r⊗ₜ[S]x))
    rw [q.commutes,show q ((1:K)⊗ₜ[B]x)=nativeCompletedOriginalPureRingMap81 e x from
      nativeOriginalCartanToSameCompletedClosedFibre_reads81 e originRead x]
    rw [same,map_mul,map_mul]
    change _=π (e (algebraMap R (R⊗[S]L) r))*π (e ((1:R)⊗ₜ[S]x))
    rw [e.commutes,nativeSameCompletedClosedScalarsRead81 res]
    rfl
  intro y
  obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t,rfl⟩ := e.surjective d
  change ∃ x,q x=π (e t)
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,by rw [map_zero,map_zero,map_zero]⟩
  | tmul r a => exact ⟨_,pure r a⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,map_add]⟩

private def nativeOldCentralScalarInCartan81 (s : S) : K⊗[B]L :=
  (1:K) ⊗ₜ[B] (algebraMap S L s)

private theorem nativeOldCentralScalarInCartan_central81 (s : S) (x : K⊗[B]L) :
    nativeOldCentralScalarInCartan81 (K:=K) (B:=B) (L:=L) s*x=x*nativeOldCentralScalarInCartan81 (K:=K) (B:=B) (L:=L) s := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k a =>
    unfold nativeOldCentralScalarInCartan81
    rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,Algebra.commutes s a]
  | add a b ha hb => rw [mul_add,add_mul,ha,hb]

/-- The character's old restrictions on S determine its descent to the
very same complete-local End. In the caller those restrictions are not
assumed: they are obtained from the nonzero actual deletion below. -/
private theorem nativeSameCompletedClosedCharFromScalar81
    (χ : K⊗[B]L →ₐ[K] K)
    (scalar : ∀ s : S, χ (nativeOldCentralScalarInCartan81 s)=res (algebraMap S R s)) :
    ∃ θ : NativeSameCompletedClosedFibre81 R D →ₐ[K] K,
      ∀ a : L, θ (nativeCompletedOriginalPureRingMap81 e a)=χ ((1:K)⊗ₜ[B]a) := by
  letI : Algebra R K := res.toRingHom.toAlgebra
  letI : Algebra S K := (res.toRingHom.comp (algebraMap S R)).toAlgebra
  letI : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ι : L→ₐ[B] K⊗[B]L := Algebra.TensorProduct.includeRight
  let g : L→ₐ[S] K :=
    { χ.toRingHom.comp ι.toRingHom with commutes' := scalar }
  let f : R⊗[S]L→ₐ[R]K := Algebra.TensorProduct.lift (Algebra.ofId R K) g (fun _ _ => Commute.all _ _)
  let h : D→ₐ[R]K := f.comp e.symm.toAlgHom
  let J := originalAlgebraClosedScalarIdeal81 R D
  have ker : RingHom.ker res.toRingHom = maximalIdeal R :=
    IsLocalRing.ker_eq_maximalIdeal res.toRingHom (fun k => ⟨algebraMap K R k,res.commutes k⟩)
  have kill (d : D) (hd : d∈J) : h d=0 := by
    change d∈ maximalIdeal R • (⊤ : Submodule R D) at hd
    refine Submodule.smul_induction_on (p:=fun x => h x=0) hd ?_ ?_
    · intro r hr a _
      rw [Algebra.smul_def,map_mul,h.commutes]
      change res r * h a=0
      have hzero : res r=0 := RingHom.mem_ker.mp (ker.symm ▸ hr)
      rw [hzero,zero_mul]
    · intro a b ha hb
      rw [map_add,ha,hb,zero_add]
  let θ₀ : (D⧸J)→+*K := Ideal.Quotient.lift J h.toRingHom kill
  have hK (k : K) : θ₀ (algebraMap K (D⧸J) k)=algebraMap K K k := by
    rw [←(Ideal.Quotient.mkₐ K J).commutes k]
    change h (algebraMap K D k)=algebraMap K K k
    rw [IsScalarTower.algebraMap_apply K R D,h.commutes]
    exact res.commutes k
  let θ : (D⧸J)→ₐ[K]K := { θ₀ with commutes' := hK }
  refine ⟨θ,fun a => ?_⟩
  change h (e ((1:R)⊗ₜ[S]a))=_
  change f (e.symm (e ((1:R)⊗ₜ[S]a)))=_
  rw [e.symm_apply_apply]
  change algebraMap R K 1 * g a = _
  rw [map_one,one_mul]
  rfl

/- The scalar consistency is deduced from the actual nonzero quotient q
deleting the free vertex of D/m_R D. Neither completed χ nor its kernel,
nor a coordinate dictionary for a separate McKay representation, is given. -/
include res in
theorem originalSameCompletedClosedCharactersFromNonzeroDeletion81
    {Q : Type u} [Ring Q] [Nontrivial Q] [Algebra K Q]
    (H : Extended (fun _ => (0:K)) (K⊗[B]L))
    (gen : Algebra.adjoin K (originalZeroCartanKarGenerators81 H)=⊤)
    (χ : Option Moment.V→(K⊗[B]L)→ₐ[K]K)
    (mark : ∀ j v,χ j (H.E v)=if v=j then 1 else 0)
    (arrow : ∀ j l,χ j (originalClosedKarLetter81 H l)=0)
    (sameCentre : ∀ t : K⊗[B]L,(∀ a,t*a=a*t)→∀ j,χ j t=χ none t)
    (del : NativeSameCompletedClosedFibre81 R D→ₐ[K]Q)
    (free : del (nativeOriginalCartanToSameCompletedClosedFibre81 e originRead (H.E none))=0) :
    ∃ θ : Option Moment.V→NativeSameCompletedClosedFibre81 R D→ₐ[K]K,
      ∀ j x, θ j (nativeOriginalCartanToSameCompletedClosedFibre81 e originRead x)=χ j x := by
  let q := nativeOriginalCartanToSameCompletedClosedFibre81 e originRead
  let s : S→+*(K⊗[B]L) := (Algebra.TensorProduct.includeRight : L→ₐ[B]K⊗[B]L).toRingHom.comp (algebraMap S L)
  let ρ : S→+*K := res.toRingHom.comp (algebraMap S R)
  have reads (r : S) : del (q (s r))=algebraMap K Q (ρ r) := by
    change del (q ((1:K)⊗ₜ[B]algebraMap S L r))=_
    rw [nativeOriginalCartanToSameCompletedClosedFibre_reads81,
      nativeCompletedOriginalPureScalarsRead81 e res,del.commutes]
    rfl
  have central (r : S) (x : K⊗[B]L) : s r*x=x*s r :=
    nativeOldCentralScalarInCartan_central81 r x
  have scalar := originalAllCharacterScalarReadsFromActualNonzeroDeletedFibre81 H s ρ central gen χ mark arrow sameCentre
    (del.comp q) free reads
  classical
  have each (j : Option Moment.V) := nativeSameCompletedClosedCharFromScalar81 e res (χ j) (scalar j)
  choose θ hθ using each
  refine ⟨θ,?_⟩
  intro j x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | tmul k a =>
    have h : k⊗ₜ[B]a=(k⊗ₜ[B](1:L))*((1:K)⊗ₜ[B]a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [h,map_mul,map_mul,map_mul]
    change θ j (q (algebraMap K (K⊗[B]L) k))*θ j (q ((1:K)⊗ₜ[B]a))=
      χ j (algebraMap K (K⊗[B]L) k)*χ j ((1:K)⊗ₜ[B]a)
    rw [q.commutes,(θ j).commutes,(χ j).commutes]
    rw [show q ((1:K)⊗ₜ[B]a)=nativeCompletedOriginalPureRingMap81 e a from
      nativeOriginalCartanToSameCompletedClosedFibre_reads81 e originRead a,hθ]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

#print axioms nativeOriginalCartanToSameCompletedClosedFibre_surjective81
#print axioms originalSameCompletedClosedCharactersFromNonzeroDeletion81
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
