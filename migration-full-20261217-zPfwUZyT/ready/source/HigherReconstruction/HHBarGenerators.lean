import HigherReconstruction.HHBarNormalChains

/-!
# §4: the normalized free generators and their weight-triangular boundary

For a right dg module over nonpositive Q, the differential of a free
generator of weight j lands in the span of generators of weights at least
j+1, with arbitrary right Q-factors. This is stronger than filtration
by arity for the purpose of lifting to acyclic targets: the unary
differential need not lower arity but does raise generator weight.
-/

namespace HigherReconstruction.HHBarMap
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R Q S T : Type*} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} (P : DGSide M Q) (U : RightAct k R S)



namespace Normal

variable (M) in
noncomputable def tensor (s : S) (w : List A) (q : Q) : NormalTerm M S Q :=
  (degenerate M S Q).mkQ ((s ⊗ₜ[k] word w) ⊗ₜ[k] q)

variable (M) in
noncomputable def freeGen (w : List A) : S →ₗ[k] NormalTerm M S Q :=
  (degenerate M S Q).mkQ.comp ((tri (word w)).flip 1)

theorem freeGen_apply (s : S) (w : List A) :
    freeGen (Q:=Q) M w s = tensor M s w 1 := rfl

theorem tensor_deg (s : S) (w : List A) (q : Q) (hw : M.u ∈ w) : tensor M s w q = 0 :=
  degenerate_mkQ M s w q hw

theorem freeGen_grade (s : S) (w : List A) : freeGen M w s ∈ normalWeight P S (degree M.g w) :=
  ⟨_,weight_one P s w,rfl⟩

theorem tensor_grade (s : S) (w : List A) (a : A) :
    tensor M s w (P.unsuspend (Finsupp.single a 1)) ∈
       normalWeight P S (degree M.g w + (M.g a + 1)) := ⟨_,weight_atom P s w a,rfl⟩

theorem tensor_mul (s : S) (w : List A) (q r : Q) :
    normalAct M r (tensor M s w q) = tensor M s w (q*r) := rfl

theorem act_freeGen (s : S) (w : List A) (q : Q) :
    normalAct M q (freeGen M w s) = tensor M s w q := by
  rw [freeGen_apply,tensor_mul,one_mul]

theorem tensor_ext {F G : NormalTerm M S Q →ₗ[k] T}
    (h : ∀ s w q, F (tensor M s w q) = G (tensor M s w q)) : F = G := by
  have e : F.comp (degenerate M S Q).mkQ = G.comp (degenerate M S Q).mkQ := free_ext h
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ z => exact LinearMap.congr_fun e z

theorem tensor_ext_on {n : ℤ} {F G : NormalTerm M S Q →ₗ[k] T}
    (h : ∀ (s : S) (w : List A) (q : Q), n ≤ degree M.g w →
            F (tensor M s w q) = G (tensor M s w q))
    {z : NormalTerm M S Q} (hz : z ∈ normalWeight P S n) : F z = G z := by
  obtain ⟨x,hx,rfl⟩ := hz
  let L := (F-G).comp (degenerate M S Q).mkQ
  have e : chainWeight P S n ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro y ⟨s,w,a,ha,rfl⟩
    have he := M.nonpos a
    exact sub_eq_zero.mpr (h s w (P.unsuspend (Finsupp.single a 1)) (by omega))
  exact sub_eq_zero.mp (show L x = 0 from e hx)

theorem boundary_ext (s : S) (w : List A) {F G : NormalTerm M S Q →ₗ[k] T}
    (h : ∀ (s' : S) (w' : List A) (q : Q), degree M.g w < degree M.g w' →
            F (tensor M s' w' q) = G (tensor M s' w' q)) :
    F (normalD P U (freeGen M w s)) = G (normalD P U (freeGen M w s)) :=
  tensor_ext_on P (fun s' w' q he => h s' w' q (by omega))
    (normalD_grade P U (freeGen_grade P s w))

theorem tensor_D (s : S) (w : List A) (q : Q) :
    normalD P U (tensor M s w q) =
      normalAct M q (normalD P U (freeGen M w s)) +
      koszulSign k (degree M.g w) • tensor M s w (P.dQ q) := by
  have h := normalD_act P U (freeGen_grade P s w) q
  rwa [act_freeGen,act_freeGen] at h

theorem tensor_span (M : Model k A R) (w : List A) : degree M.g w ≤ 0 := by
  have h := degree_le_length M.g M.nonpos w
  omega

/-- k-linear families of normalized generating vectors extend uniquely
to the right-linear map given by the terminal action on each tensor. -/
noncomputable def extend (M : Model k A R) (V : RightAct k Q T) (f : List A → S →ₗ[k] T)
    (hf : ∀ (s : S) w, M.u ∈ w → f w s = 0) : NormalTerm M S Q →ₗ[k] T :=
  (degenerate M S Q).liftQ (gen (fun w => V.act.flip.comp (f w))) (by
    apply (degenerate_le_ker M _).mpr
    intro s w q hw
    rw [gen_word,LinearMap.comp_apply,hf s w hw,map_zero,LinearMap.zero_apply])

theorem extend_tensor (V : RightAct k Q T) (f : List A → S →ₗ[k] T)
    (hf : ∀ (s : S) w, M.u ∈ w → f w s = 0) (s : S) (w : List A) (q : Q) :
    extend M V f hf (tensor M s w q) = V.act q (f w s) := by
  change gen (fun w => V.act.flip.comp (f w)) ((s ⊗ₜ[k] word w) ⊗ₜ[k] q) = _
  rw [gen_word]
  rfl

theorem extend_freeGen (V : RightAct k Q T) (f : List A → S →ₗ[k] T)
    (hf : ∀ (s : S) w, M.u ∈ w → f w s = 0) (s : S) (w : List A) :
    extend M V f hf (freeGen M w s) = f w s := by
  rw [freeGen_apply,extend_tensor,V.one]

theorem extend_right (V : RightAct k Q T) (f : List A → S →ₗ[k] T)
    (hf : ∀ (s : S) w, M.u ∈ w → f w s = 0) (z : NormalTerm M S Q) (q : Q) :
    extend M V f hf (normalAct M q z) = V.act q (extend M V f hf z) := by
  have e : (extend M V f hf).comp (normalAct M q) = (V.act q).comp (extend M V f hf) := by
    apply tensor_ext
    intro s w r
    rw [LinearMap.comp_apply,tensor_mul,extend_tensor,LinearMap.comp_apply,extend_tensor,V.mul]
  exact LinearMap.congr_fun e z

theorem extend_unique (V : RightAct k Q T) (f : List A → S →ₗ[k] T)
    (hf : ∀ (s : S) w, M.u ∈ w → f w s = 0) (F : NormalTerm M S Q →ₗ[k] T)
    (right : ∀ z q, F (normalAct M q z) = V.act q (F z))
    (value : ∀ s w, F (freeGen M w s) = f w s) : F = extend M V f hf := by
  apply tensor_ext
  intro s w q
  rw [extend_tensor,← act_freeGen,right,value]

#print axioms boundary_ext
#print axioms extend_right
#print axioms extend_unique

end Normal
end HigherReconstruction.HHBarMap

