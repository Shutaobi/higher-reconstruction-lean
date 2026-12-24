import HigherReconstruction.PaperJoins.Sec033ActualEvenPeriodFrameReindexQResidue

/-! A genuine period-linear integer Taylor array of either physical
branch is exactly the even-Laurent unfolding of its folded parity array
on the true residue labels. This provides the precise comparison needed
to apply parity-graded minimal uniqueness without assuming q-linearity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k A B : Type*} [Field k]
set_option maxHeartbeats 1200000

/-- Slot linearity in all central period powers, for different source
and target basis types as required by actual morphisms. -/
def RelativePeriodArray33 (s : ℤ) (f : List (A×ℤ) → Letters k (B×ℤ)) : Prop :=
  ∀ (l r : List (A×ℤ)) (a : A) (i n : ℤ),
    f (l++(a,i+s*n)::r)=shift (s*n) (f (l++(a,i)::r))

theorem originalUnfolded_is_relative33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (p : ℤ) (f : List A→Letters k B) (hf : Parity g h p f) :
    RelativePeriodArray33 (factor d) (lift d g h p f) := by
  intro l r a i n
  cases d
  · change lift false g h p f (l ++ (a,i+1*n)::r) = shift (1*n) (lift false g h p f (l ++ (a,i)::r))
    simpa only [one_mul] using even_slot g h p f l r a i n
  · exact hf.odd_slot l r a i n

/-- The reindexed full Taylor array (not yet folded). -/
def relativeReindexedArray33 (d : Bool) (f : List (A×ℤ)→Letters k (B×ℤ)) :
    List (RelativeBaseLabel33 d A×ℤ) → Letters k (RelativeBaseLabel33 d B×ℤ) :=
  fun w => relativeFrameLinear33 d (f (w.map (relativeFrameEquiv33 d).symm))

theorem relativeReindexed_slot33 (d : Bool) (f : List (A×ℤ)→Letters k (B×ℤ))
    (hf : RelativePeriodArray33 (factor d) f) :
    RelativePeriodArray33 1 (relativeReindexedArray33 d f) := by
  intro l r a i n
  have hback : (relativeFrameEquiv33 d).symm (a,i+1*n) =
      (((relativeFrameEquiv33 d).symm (a,i)).1,
       ((relativeFrameEquiv33 d).symm (a,i)).2+factor d*n) := by
    apply (relativeFrameEquiv33 d).injective
    rw [Equiv.apply_symm_apply,relativeFrame_period33,Equiv.apply_symm_apply,one_mul]
  unfold relativeReindexedArray33
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons,hback]
  rw [hf (l.map (relativeFrameEquiv33 d).symm) (r.map (relativeFrameEquiv33 d).symm)
    ((relativeFrameEquiv33 d).symm (a,i)).1 ((relativeFrameEquiv33 d).symm (a,i)).2 n,
    relativeFrameLinear_period33,one_mul]

private theorem relativeArray_plain_with_prefix33 {U V : Type*}
    {f : List (U×ℤ)→Letters k (V×ℤ)} (hf : RelativePeriodArray33 1 f)
    (v w : List (U×ℤ)) :
    f (v++w)=shift (w.map Prod.snd).sum (f (v++plain (w.map Prod.fst))) := by
  induction w generalizing v with
  | nil => simp [plain]
  | cons a w ih =>
    rcases a with ⟨b,i⟩
    have h := hf v w b 0 i
    simp only [one_mul,zero_add] at h
    rw [h]
    have e := ih (v++[(b,0)])
    simp only [List.append_assoc,List.singleton_append] at e
    rw [e,shift_join]
    simp only [List.map_cons,List.sum_cons,plain]
    rw [add_comm]

theorem relativeArray_plain33 {U V : Type*}
    {f : List (U×ℤ)→Letters k (V×ℤ)} (hf : RelativePeriodArray33 1 f)
    (w : List (U×ℤ)) :
    f w=shift (w.map Prod.snd).sum (f (plain (w.map Prod.fst))) := by
  simpa only [List.nil_append] using relativeArray_plain_with_prefix33 hf [] w

private theorem relativeReindexed_grade33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (p : ℤ) (f : List (A×ℤ)→Letters k (B×ℤ))
    (hf : ∀ w b, b ∈ (f w).support → wt d h b = degree (wt d g) w+p)
    (w : List (RelativeBaseLabel33 d A×ℤ)) (b : RelativeBaseLabel33 d B×ℤ)
    (hb : b∈(relativeReindexedArray33 d f w).support) :
    wt false (relativeBaseGrade33 d h) b=degree (wt false (relativeBaseGrade33 d g)) w+p := by
  change b ∈ (Finsupp.mapDomain (relativeFrameEquiv33 d)
    (f (w.map (relativeFrameEquiv33 d).symm))).support at hb
  obtain ⟨b',hb',e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  subst b
  rw [relativeFrame_grade33,hf _ _ hb']
  congr 1
  simp only [degree,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have e := relativeFrame_grade33 d g ((relativeFrameEquiv33 d).symm a)
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

/-- The actual folded parity array: q residue retained iff odd branch.
The coefficient projection forgets only the genuine u powers. -/
def relativeFoldArray33 (d : Bool) (f : List (A×ℤ)→Letters k (B×ℤ)) :
    List (RelativeBaseLabel33 d A) → Letters k (RelativeBaseLabel33 d B) :=
  fun w => forget (relativeReindexedArray33 d f (plain w))

theorem relativeFoldArray_parity33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (p : ℤ) (f : List (A×ℤ)→Letters k (B×ℤ))
    (hf : ∀ w b,b ∈ (f w).support → wt d h b = degree (wt d g) w+p) :
    Parity (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p (relativeFoldArray33 d f) := by
  intro w a ha
  change a∈(Finsupp.mapDomain Prod.fst (relativeReindexedArray33 d f (plain w))).support at ha
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  have hg := relativeReindexed_grade33 d g h p f hf (plain w) x hx
  rw [degree_plain] at hg
  rw [←e]
  change relativeBaseGrade33 d h x.1+2*x.2=degree (relativeBaseGrade33 d g) w+p at hg
  unfold Int.ModEq
  omega

/-- Exact inverse to folding for *arbitrary* period-balanced graded
Taylor arrays, without a q-linearity assumption. This is not a
comparison of only unary terms or cohomology. -/
theorem relativeArray_reconstruct33 (d : Bool) (g : A→ℤ) (h : B→ℤ)
    (p : ℤ) (f : List (A×ℤ)→Letters k (B×ℤ))
    (hb : RelativePeriodArray33 (factor d) f)
    (hg : ∀ w b,b ∈ (f w).support → wt d h b = degree (wt d g) w+p) :
    relativeReindexedArray33 d f =
      lift false (relativeBaseGrade33 d g) (relativeBaseGrade33 d h) p (relativeFoldArray33 d f) := by
  funext w
  rw [lift_even,lift_plain,relativeFoldArray33]
  have h0 : ∀ b∈(relativeReindexedArray33 d f (plain (w.map Prod.fst))).support,
      wt false (relativeBaseGrade33 d h) b=degree (relativeBaseGrade33 d g) (w.map Prod.fst)+p := by
    intro b hb'
    have e := relativeReindexed_grade33 d g h p f hg (plain (w.map Prod.fst)) b hb'
    rw [degree_plain] at e
    exact e
  rw [move_forget false _ _ h0]
  exact relativeArray_plain33 (relativeReindexed_slot33 d f hb) w

#print axioms originalUnfolded_is_relative33
#print axioms relativeReindexed_slot33
#print axioms relativeFoldArray_parity33
#print axioms relativeArray_reconstruct33
end HigherReconstruction.Characteristic.Unfold
