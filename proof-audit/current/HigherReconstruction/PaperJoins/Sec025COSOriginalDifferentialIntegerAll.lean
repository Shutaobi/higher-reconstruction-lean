import HigherReconstruction.PaperJoins.Sec025COSBareLinearFixedHomInjective
import HigherReconstruction.PaperJoins.Sec025COSDJActualRangeComplete
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInsertionWeight21
import HigherReconstruction.DiagonalBRTVLiteralCOSDecodedSplitAt21

/-! The integer grading on the *un-normalized actual* generator is read in
the original word algebra on source blocks. Uses the native raw
insertion-weight and split-weight theorems. No global strict unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A : Type} [Field k] {J : ℤ → Type}

def packedBlockWords21 (k : Type) [Field k] {A : Type} {J : ℤ → Type} (e : A ≃ Sigma J) :
    RawBlockAlgebra21 k J →ₐ[k] Words k (List A) :=
  FreeAlgebra.lift k (fun b : NonemptyBlock21 J => word [b.val.map e.symm])

theorem packed_degree_back21 (e : A ≃ Sigma J) (g : A → ℤ) (h : ∀ a, susp J (e a)=g a)
    (w : List (Sigma J)) : degree g (w.map e.symm)=degree (susp J) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change g (e.symm a)+degree g (w.map e.symm)=susp J a+degree (susp J) w
    rw [←h,Equiv.apply_symm_apply,ih]

theorem actual_packed_oneBlock_integer21 (e : A ≃ Sigma J) (g : A → ℤ) (h : ∀ a, susp J (e a)=g a)
    (w : List (Sigma J)) :
    packedBlockWords21 k e (bareCobOneBlock21 k w)∈
      BarTriangular.Homogeneous k (fun b : List A => degree g b+1) (degree (susp J) w+1) := by
  by_cases ne : w=[]
  · subst w
    have h0 : bareCobOneBlock21 k ([] : List (Sigma J))=0 := by simp [bareCobOneBlock21]
    rw [h0,map_zero]
    exact Submodule.zero_mem _
  have rep : bareCobOneBlock21 k w=bareBlock21 k ⟨w,ne⟩ := by simp [bareCobOneBlock21,ne]
  have read : packedBlockWords21 k e (bareBlock21 k ⟨w,ne⟩)=word [w.map e.symm] :=
    FreeAlgebra.lift_ι_apply (R:=k) _ (⟨w,ne⟩ : NonemptyBlock21 J)
  have idx : degree (fun b : List A => degree g b+1) [w.map e.symm]=degree (susp J) w+1 := by
    change (degree g (w.map e.symm)+1)+0=degree (susp J) w+1
    rw [packed_degree_back21 e g h,add_zero]
  rw [rep,read,←idx]
  exact word_grade (k:=k) (fun b : List A => degree g b+1) [w.map e.symm]

theorem actual_packed_oneBlockLinear_integer21 (e : A ≃ Sigma J) (g : A → ℤ) (h : ∀ a, susp J (e a)=g a)
    {n : ℤ} (z : Words k (Sigma J)) (hz : z∈BarTriangular.Homogeneous k (susp J) n) :
    packedBlockWords21 k e (bareCobOneBlockLinear21 k z)∈
      BarTriangular.Homogeneous k (fun b : List A => degree g b+1) (n+1) := by
  let F:Words k (Sigma J)→ₗ[k] Words k (List A):=
    (packedBlockWords21 k e).toLinearMap.comp (bareCobOneBlockLinear21 k)
  change F z∈_
  apply BarTriangular.map_mem_of_single F z
  intro w hw
  have support : (↑z.support : Set (FreeMonoid (Sigma J))) ⊆
      {v | degree (susp J) (FreeMonoid.toList v)=n} :=
    (Finsupp.mem_supported k _).mp hz
  have gr : degree (susp J) (FreeMonoid.toList w)=n := support hw
  change packedBlockWords21 k e (bareCobOneBlockLinear21 k (word (FreeMonoid.toList w)))∈_
  rw [bareCobOneBlockLinear_word21,←gr]
  exact actual_packed_oneBlock_integer21 e g h (FreeMonoid.toList w)

private theorem gradeSum21 {E I : Type} [AddCommMonoid E] [Module k E]
    (S : Submodule k E) (l : List I) (f : I → E) (h : ∀ i ∈ l, f i∈S) :
    (l.map f).sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a l ih => exact S.add_mem (h a (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem actual_packed_original_raw_block_d_integer21 (e : A ≃ Sigma J) (g : A → ℤ)
    (h : ∀ a, susp J (e a)=g a) (m : Ops k (Sigma J)) (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) :
    packedBlockWords21 k e (rawCobDifferential21 m (bareCobOneBlock21 k w))∈
      BarTriangular.Homogeneous k (fun b : List A => degree g b+1) (degree (susp J) w+1+1) := by
  let φ:=packedBlockWords21 k e
  let S:=BarTriangular.Homogeneous k (fun b : List A => degree g b+1) (degree (susp J) w+1+1)
  change φ (rawCobDifferential21 m (bareCobOneBlock21 k w)) ∈ S
  by_cases ne : w=[]
  · subst w
    have h0 : bareCobOneBlock21 k ([] : List (Sigma J))=0 := by simp [bareCobOneBlock21]
    rw [h0,map_zero,map_zero]
    exact Submodule.zero_mem _
  have rep : bareCobOneBlock21 k w=bareBlock21 k ⟨w,ne⟩ := by simp [bareCobOneBlock21,ne]
  rw [rep,rawCobDifferential_block21,bareCobBlockDifferential21,map_sub]
  apply S.sub_mem
  · rw [insertionBar_word,map_list_sum,map_list_sum]
    simp only [List.map_map]
    apply gradeSum21
    rintro ⟨l,c,r⟩ hs
    exact actual_packed_oneBlockLinear_integer21 e g h _ (cosOriginalInsertAt_grade21 hm hs)
  · rw [map_list_sum,List.map_map]
    apply gradeSum21
    rintro ⟨l,r⟩ hs
    have prod := grade_mul (actual_packed_oneBlock_integer21 (k:=k) e g h l)
      (actual_packed_oneBlock_integer21 (k:=k) e g h r)
    rw [blockSplitDegree21 w l r (mem_splits.mp hs)] at prod
    change φ (koszulSign k (degree (susp J) l+1-1) •
      (bareCobOneBlock21 k l * bareCobOneBlock21 k r))∈S
    rw [map_smul,map_mul]
    exact S.smul_mem _ prod

#print axioms actual_packed_oneBlockLinear_integer21
#print axioms actual_packed_original_raw_block_d_integer21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! Suffix after actual_packed_original_raw_block_d_integer21. At fixed
endpoints this is an exact coefficient read, not a set-theoretic
injectivity guess and not a comparison after factoring out units. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
variable {k A O : Type} [Field k] {H : Incidence A O} {J : ℤ → Type}

theorem actual_packed_originalHom_coefficients21 (e : A ≃ Sigma J) (i t : O)
    (x : Macro H i t →₀ k) :
    packedBlockWords21 k e (bareLinear k e i t x) =
      Finsupp.mapDomain (fun P : Macro H i t => FreeMonoid.ofList P.val) x := by
  let G : (Macro H i t →₀ k) →ₗ[k] Words k (List A) :=
    Finsupp.lmapDomain k k (fun P : Macro H i t => FreeMonoid.ofList P.val)
  change packedBlockWords21 k e (bareLinear k e i t x)=G x
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single P c =>
    have rb : bareLinear k e i t (Finsupp.single P c)=c • bareRead k e P :=
      Finsupp.linearCombination_single (v:=fun p : Macro H i t => bareRead k e p) k c P
    have w : packedBlockWords21 k e (bareRead k e P)=word P.val :=
      bareRead_recovers_original_words21 e P
    rw [rb,map_smul,w]
    change c • Finsupp.single (FreeMonoid.ofList P.val) (1:k) =
      Finsupp.mapDomain (fun p : Macro H i t => FreeMonoid.ofList p.val) (Finsupp.single P c)
    rw [Finsupp.mapDomain_single,Finsupp.smul_single']
    change Finsupp.single (FreeMonoid.ofList P.val) (c*1)=Finsupp.single (FreeMonoid.ofList P.val) c
    rw [mul_one]

def originalSourceIntSlice21 (k : Type) [Field k] (g : A → ℤ) (i t : O) (n : ℤ) :
    Submodule k (Macro H i t →₀ k) :=
  Finsupp.supported k k {P : Macro H i t | degree (fun b : List A => degree g b+1) P.val=n}

theorem actual_fixedHom_integer_iff_packed21 (e : A ≃ Sigma J) (g : A → ℤ) (i t : O) (n : ℤ)
    (x : Macro H i t →₀ k) :
    x∈originalSourceIntSlice21 (H:=H) k g i t n ↔
      packedBlockWords21 k e (bareLinear k e i t x)∈BarTriangular.Homogeneous k (fun b : List A => degree g b+1) n := by
  classical
  let f : Macro H i t → FreeMonoid (List A) := fun P => FreeMonoid.ofList P.val
  have inj : Function.Injective f := by
    intro P Q h
    exact Subtype.ext (congrArg FreeMonoid.toList h)
  rw [actual_packed_originalHom_coefficients21]
  constructor
  · intro hx
    apply (Finsupp.mem_supported k _).mpr
    intro w hw
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
    have src : (↑x.support : Set (Macro H i t)) ⊆
        {P | degree (fun b : List A => degree g b+1) P.val=n} := (Finsupp.mem_supported k _).mp hx
    exact src hP
  · intro hx
    apply (Finsupp.mem_supported k _).mpr
    intro P hP
    have hr : f P ∈ (Finsupp.mapDomain f x).support := by
      apply Finsupp.mem_support_iff.mpr
      rw [Finsupp.mapDomain_apply inj]
      exact Finsupp.mem_support_iff.mp hP
    have src : (↑(Finsupp.mapDomain f x).support : Set (FreeMonoid (List A))) ⊆
        {w | degree (fun b : List A => degree g b+1) (FreeMonoid.toList w)=n} :=
      (Finsupp.mem_supported k _).mp hx
    exact src hr

#print axioms actual_packed_originalHom_coefficients21
#print axioms actual_fixedHom_integer_iff_packed21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end

/-! After the true block-degree and fixed-Hom coefficient reflection.
Extend the existing native integer estimate by its *genuine* Leibniz
rule. All decoded words retain original colors, even at the empty path. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open COSLift
open scoped BigOperators
variable {k A O : Type} [Field k] {H : Incidence A O} {J : ℤ → Type}

theorem actual_packed_d_each_original_macro21 (e : A ≃ Sigma J) (g : A → ℤ)
    (h : ∀ a, susp J (e a)=g a) (m : Ops k (Sigma J)) (hm : ContactDescent.Small.Minimal (susp J) m)
    {i t : O} (X : Macro H i t) :
    packedBlockWords21 k e (rawCobDifferential21 m (bareRead k e X)) ∈
      BarTriangular.Homogeneous k (fun b : List A => degree g b+1) (degree (fun b : List A => degree g b+1) X.val+1) := by
  let μ : List A→ℤ := fun b => degree g b+1
  let B:=bareCobOneBlock21 k (J:=J)
  let φ:=packedBlockWords21 k e
  let d:=rawCobDifferential21 m
  let σ:=rawCobParity21 k J
  have gr (v : List A) : degree (susp J) (v.map e)=degree g v := by
    induction v with
    | nil => rfl
    | cons a r ih =>
      change susp J (e a)+degree (susp J) (r.map e)=g a+degree g r
      rw [h,ih]
  have all (bs : List (List A)) : ∀ {s t : O} (_ : ∀ b∈bs, b≠[]) (_ : H.Path s t bs.flatten),
      φ (d ((bs.map (fun b=>B (b.map e))).prod)) ∈ BarTriangular.Homogeneous k μ (degree μ bs+1) := by
    induction bs with
    | nil =>
      intro s t _ _
      change φ (rawCobDifferential21 m 1)∈_
      rw [rawCobDifferential_one21,map_zero]
      exact Submodule.zero_mem _
    | cons b bs ih =>
      intro s t ne path
      have hb:=ne b (by simp)
      have nr : ∀ v∈bs, v≠[] := fun v hv => ne v (List.mem_cons_of_mem _ hv)
      obtain ⟨j,_,tail⟩:=cut (show H.Path s t (b++bs.flatten) from path)
      let Y : Macro H j t := ⟨bs,nr,tail⟩
      have gY : φ (bareRead k e Y) ∈ BarTriangular.Homogeneous k μ (degree μ bs) := by
        have rd : φ (bareRead k e Y)=word bs := bareRead_recovers_original_words21 e Y
        rw [rd]
        exact word_grade (k:=k) μ bs
      have dY:=ih nr tail
      change φ (d (bareRead k e Y))∈BarTriangular.Homogeneous k μ (degree μ bs+1) at dY
      have dX : φ (d (B (b.map e)))∈BarTriangular.Homogeneous k μ (μ b+1) := by
        have row := actual_packed_original_raw_block_d_integer21 e g h m hm (b.map e)
        rw [gr] at row
        exact row
      have gX : φ (B (b.map e))∈BarTriangular.Homogeneous k μ (μ b) := by
        have a:=actual_packed_oneBlock_integer21 (k:=k) e g h (b.map e)
        rw [gr] at a
        exact a
      have nb : b.map e≠[] := by simpa using hb
      have rep : B (b.map e)=bareBlock21 k ⟨b.map e,nb⟩ := by simp [B,bareCobOneBlock21,nb]
      have sg : σ (B (b.map e))=koszulSign k (degree (susp J) (b.map e)+1) • B (b.map e) := by
        rw [rep]
        exact rawCobParity_block21 _
      have sX : φ (σ (B (b.map e)))∈BarTriangular.Homogeneous k μ (μ b) := by
        rw [sg,map_smul]
        exact (BarTriangular.Homogeneous k μ _).smul_mem _ gX
      have term₁:=grade_mul dX gY
      have term₂:=grade_mul sX dY
      have e₁ : (μ b+1)+degree μ bs=(μ b+degree μ bs)+1 := by omega
      have e₂ : μ b+(degree μ bs+1)=(μ b+degree μ bs)+1 := by omega
      rw [e₁] at term₁
      rw [e₂] at term₂
      change φ (rawCobDifferential21 m (B (b.map e) * bareRead k e Y))∈BarTriangular.Homogeneous k μ ((μ b+degree μ bs)+1)
      rw [rawCobDifferential_leibniz21,map_add,map_mul,map_mul]
      exact (BarTriangular.Homogeneous k μ _).add_mem term₁ term₂
  exact all X.val X.property.1 X.property.2

theorem actual_packed_d_all_original_integer_slice21 (e : A ≃ Sigma J) (g : A → ℤ)
    (h : ∀ a, susp J (e a)=g a) (m : Ops k (Sigma J)) (hm : ContactDescent.Small.Minimal (susp J) m)
    {i t : O} (n : ℤ) (x : Macro H i t →₀ k) (hx : x∈originalSourceIntSlice21 (H:=H) k g i t n) :
    packedBlockWords21 k e (rawCobDifferential21 m (bareLinear k e i t x)) ∈
      BarTriangular.Homogeneous k (fun b : List A => degree g b+1) (n+1) := by
  classical
  let μ : List A→ℤ := fun b => degree g b+1
  let S:=BarTriangular.Homogeneous k μ (n+1)
  let φ:=packedBlockWords21 k e
  let d:=rawCobDifferential21 m
  let F: (Macro H i t→₀k) →ₗ[k] Words k (List A):=φ.toLinearMap.comp (d.comp (bareLinear k e i t))
  have support : (↑x.support : Set (Macro H i t)) ⊆ {P | degree μ P.val=n} :=
    (Finsupp.mem_supported k _).mp hx
  have dec : (∑ P ∈ x.support, Finsupp.single P (x P))=x := Finsupp.sum_single x
  have image : F x=∑ P ∈ x.support, F (Finsupp.single P (x P)) := (congrArg F dec.symm).trans (map_sum F _ _)
  change F x∈S
  rw [image]
  apply S.sum_mem
  intro P hs
  have hp := actual_packed_d_each_original_macro21 e g h m hm P
  have ht : degree μ P.val=n := support hs
  change φ (d (bareRead k e P))∈BarTriangular.Homogeneous k μ (degree μ P.val+1) at hp
  rw [ht] at hp
  have rb : bareLinear k e i t (Finsupp.single P (x P))=x P • bareRead k e P :=
    Finsupp.linearCombination_single (v:=fun p : Macro H i t => bareRead k e p) k (x P) P
  change φ (d (bareLinear k e i t (Finsupp.single P (x P)))) ∈ S
  rw [rb,map_smul,map_smul]
  exact S.smul_mem _ hp

#print axioms actual_packed_d_each_original_macro21
#print axioms actual_packed_d_all_original_integer_slice21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
end
