import HigherReconstruction.PaperJoins.Sec031OddCliffordPhysicalGridAffineFirstMoments
import HigherReconstruction.PaperJoins.Sec031OriginalEvenSingletonAllJAffineWithoutGraphAssumption

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open scoped Classical BigOperators

/-- Recenter the real ordinal-node grid at the integral parts of the actual
ground exponents. Supports negative b and both parities simultaneously. -/
theorem original_recentered_half_grid31 {k : Type} [Field k] [CharZero k]
    {m : ℕ} (hm : 0<m) (b : Fin m → ℤ)
    {V : Type} [AddCommGroup V] [Module k V] (C : V) (L : Fin m → V) :
    (∑ v : Fin m → Fin (m+1), (∏ i, graphNodeWeight31 m (v i) (((b i%2:ℤ):k)/2)) •
      (C + ∑ i, (((b i/2 + ((v i).val:ℤ)):ℤ):k) • L i)) =
        C + ∑ i, ((b i:k)/2) • L i := by
  let base := C + ∑ i, ((b i/2:ℤ):k) • L i
  have split (v : Fin m → Fin (m+1)) : C + ∑ i, (((b i/2 + ((v i).val:ℤ)):ℤ):k) • L i =
      base + ∑ i, ((v i).val:k) • L i := by
    simp [base,add_smul,Finset.sum_add_distrib,add_assoc]
  simp_rw [split]
  rw [original_odd_grid_actual_affine31 m hm]
  change (C + ∑ i, ((b i/2:ℤ):k) • L i) + ∑ i, (((b i%2:ℤ):k)/2) • L i = _
  rw [add_assoc,← Finset.sum_add_distrib]
  apply congrArg (C+·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul]
  apply congrArg (fun z : k => z • L i)
  have h : 2*((b i/2:ℤ):k)+((b i%2:ℤ):k) = (b i:k) := by
    exact_mod_cast (show 2*(b i/2) + b i%2 = b i by omega)
  linear_combination h/2

open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold

private theorem mixed_graph_node_relabel31 {k S : Type} [Field k] (h tot : ℤ)
    (a : S × ℤ →₀ k) :
    Finsupp.lmapDomain k k (fun q : S × ℤ => (q.1,2*q.2+tot-2*h)) (shift h a) =
      shift tot (double a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single z u =>
    rcases z with ⟨x,i⟩
    simp only [shift_single,double_single,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rw [show 2*(i+h)+tot-2*h = 2*i+tot by ring]

universe u
set_option maxHeartbeats 750000 in
/-- A genuine transference lemma on the actual stored single-vertex
component, with the same finite samples as physicalOddCF31. This is a
conditional algebraic implication only; its hypothesis is the actual even
component's graph identity, not odd Q₂=0 and not a presentation of the latter. -/
theorem genuine_mixed_graph_half_recenter31 {k I : Type} [Field k] [CharZero k]
    [Fintype I] [DecidableEq I] {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : List (E P)) (odd : ¬∀z∈w,z.2%2=0)
    (C : E P →₀ k) (L : Fin w.length → (E P →₀ k))
    (actual : ∀ t : Fin w.length → ℤ,
      Unsuspend.component A o P [j] (List.ofFn fun i => ((w.get i).1,t i)) =
      shift (∑ i,t i) (C+∑ i,(t i:k) • L i)) :
    physicalOddCF31 A o P [j] w =
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun x:P.S => (P.size x:ℤ)) w) •
      shift (w.map Prod.snd).sum
        (double (C+∑ i : Fin w.length, (((w.get i).2:k)/2) • L i)) := by
  classical
  have hlen : 0<w.length := by
    cases w with
    | nil => simp at odd
    | cons _ _ => simp
  let b (i : Fin w.length) := (w.get i).2
  let t (v : Fin w.length → Fin (w.length+1)) (i : Fin w.length) := b i/2+((v i).val:ℤ)
  let W (v : Fin w.length → Fin (w.length+1)) :=
    ∏ i, graphNodeWeight31 w.length (v i) (((b i%2:ℤ):k)/2)
  let tot := (w.map Prod.snd).sum
  let T : (E P →₀ k) →ₗ[k] (E P →₀ k) := (shift tot).comp double
  let V (v : Fin w.length → Fin (w.length+1)) := C+∑ i, (t v i:k) • L i
  have ar (v : Fin w.length → Fin (w.length+1)) :
      Finsupp.lmapDomain k k (fun q : E P => (q.1,2*q.2+tot-2*(∑ i,t v i)))
        (Unsuspend.component A o P [j] (List.ofFn fun i => ((w.get i).1,t v i))) = T (V v) := by
    rw [actual,mixed_graph_node_relabel31]
    rfl
  have moment : (∑ v, W v • V v) = C+∑ i,((b i:k)/2) • L i :=
    original_recentered_half_grid31 hlen b C L
  have moved : (∑ v, W v • T (V v)) = T (C+∑ i, ((b i:k)/2) • L i) := by
    rw [← moment,map_sum T]
    apply Finset.sum_congr rfl
    intro v _
    rw [map_smul]
  unfold physicalOddCF31
  dsimp only
  rw [if_neg odd]
  have nativeWidth : 2*([j].length-1)+w.length=w.length := by simp
  rw [nativeWidth]
  let sx := Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
    (fun x:P.S => (P.size x:ℤ)) w)
  change sx • (∑ v, W v •
      Finsupp.lmapDomain k k (fun q : E P => (q.1,2*q.2+tot-2*(∑ i,t v i)))
        (Unsuspend.component A o P [j] (List.ofFn fun i => ((w.get i).1,t v i)))) =
    sx • T (C+∑ i, ((b i:k)/2) • L i)
  simp_rw [ar]
  exact congrArg (fun a : E P →₀ k => sx • a) moved

#print axioms genuine_mixed_graph_half_recenter31

private theorem native_double_of_shift31 {k S : Type} [Field k] (t : ℤ) (a : S×ℤ →₀ k) :
    double (shift t a) = shift (2*t) (double a) := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single z u => simp [mul_add]

private theorem native_even_word_cross_multiple31 {S : Type} (d : S→ℤ) (w : List (S×ℤ))
    (he : ∀ z∈w,z.2%2=0) :
    ∃ n : ℤ, HigherReconstruction.Characteristic.Unfold.cross true d w = 2*n := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons x w ih =>
    have hx : x.2%2=0 := he x (by simp)
    have hx' : 2*(x.2/2)=x.2 := by omega
    obtain ⟨n,hn⟩ := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    refine ⟨x.2/2*origin d w+n,?_⟩
    simp only [HigherReconstruction.Characteristic.Unfold.cross,step,one_mul,hn]
    linear_combination - (origin d w)*hx'

/-- Both branches of the original definition now give one expression in the
actual *all-parity* square-root PBW complex. No restriction to positive
exponents or to selected exterior coefficients. -/
theorem genuine_whole_graph_half_recenter31 {k I : Type} [Field k] [CharZero k]
    [Fintype I] [DecidableEq I] {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : List (E P))
    (C : E P →₀ k) (L : Fin w.length → (E P →₀ k))
    (actual : ∀ t : Fin w.length → ℤ,
      Unsuspend.component A o P [j] (List.ofFn fun i => ((w.get i).1,t i)) =
      shift (∑ i,t i) (C+∑ i,(t i:k) • L i)) :
    physicalOddCF31 A o P [j] w =
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun x:P.S => (P.size x:ℤ)) w) •
      shift (w.map Prod.snd).sum
        (double (C+∑ i : Fin w.length, (((w.get i).2:k)/2) • L i)) := by
  classical
  by_cases even : ∀ z∈w,z.2%2=0
  · let t (i : Fin w.length) := (w.get i).2/2
    let H (z : E P) : E P := (z.1,z.2/2)
    have eh (i : Fin w.length) : 2*t i=(w.get i).2 := by
      have twoHalf (n : ℤ) (hn : n%2=0) : 2*(n/2)=n := by omega
      exact twoHalf (w.get i).2 (even (w.get i) (List.get_mem w i))
    have divide (i : Fin w.length) : (t i:k) = ((w.get i).2:k)/2 := by
      apply (eq_div_iff (by norm_num : (2:k)≠0)).mpr
      exact_mod_cast (show t i*2=(w.get i).2 by rw [mul_comm,eh])
    have rep : (List.ofFn fun i => ((w.get i).1,t i)) = w.map H :=
      (List.ofFn_comp' w.get H).trans (congrArg (List.map H) (List.ofFn_get w))
    have rep2 : (List.ofFn fun i : Fin w.length => (w.get i).2) = w.map Prod.snd :=
      (List.ofFn_comp' w.get Prod.snd).trans (congrArg (List.map Prod.snd) (List.ofFn_get w))
    have total : 2*(∑ i,t i) = (w.map Prod.snd).sum := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ i : Fin w.length,(w.get i).2 := Finset.sum_congr rfl (fun i _ => eh i)
        _ = _ := (Fin.sum_ofFn _).symm.trans (congrArg List.sum rep2)
    obtain ⟨n,hn⟩ := native_even_word_cross_multiple31 (fun x:P.S => (P.size x:ℤ)) w even
    have signOne : Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
        (fun x:P.S => (P.size x:ℤ)) w)=1 := by
      rw [hn]
      simpa only [mul_one] using
        (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.sign_pair (k:=k) n 1)
    have ht := actual t
    rw [rep] at ht
    rw [signOne,one_smul]
    unfold physicalOddCF31
    dsimp only
    rw [if_pos even]
    change double (Unsuspend.component A o P [j] (w.map H)) = _
    rw [ht,native_double_of_shift31,total]
    simp_rw [divide]
  · exact genuine_mixed_graph_half_recenter31 A o P j w even C L actual

#print axioms genuine_whole_graph_half_recenter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open scoped Classical BigOperators

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.FormalDiagonalHessian

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K] {m : ℕ}


omit [CharZero k] in
/-- Collect the actual colour weights by the unique Euler slot; the resulting
intercept and slopes are independent of every Laurent number t_i. -/
theorem actual_colour_constant_and_slopes31 {V : Type} [AddCommGroup V] [Module k V]
    (j : Weight.Key I) (v : (Fin m → Option I) → V) :
    ∃ (C : V) (L : Fin m → V), ∀ t : Fin m → ℤ,
      (∑ c ∈ Star.Occurrence.colourings j m,
       (if (none : Option I)∈j.s then ∑ i, if c i=none then (t i:k) else 0 else 1) • v c) =
       C+∑ i,(t i:k) • L i := by
  classical
  by_cases useEuler : (none : Option I) ∈ j.s
  · refine ⟨0,fun i => ∑ c ∈ Star.Occurrence.colourings j m,
          if c i=none then v c else 0,?_⟩
    intro t
    simp only [if_pos useEuler,Finset.sum_smul,zero_add,Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : c i=none
    · simp [hc]
    · simp [hc]
  · refine ⟨∑ c ∈ Star.Occurrence.colourings j m,v c,fun _ => 0,?_⟩
    intro t
    simp [useEuler]

/-- Unconditional polynomiality of the complete actual Laurent singleton,
in the precise normalization required by physicalOddCF31. -/
theorem original_CF_even_singleton_cl_affine31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (x : Fin m → P.S) :
    ∃ (C : E P →₀ k) (L : Fin m → (E P →₀ k)), ∀ t : Fin m → ℤ,
      Unsuspend.component A o P [j] (List.ofFn fun i => (x i,t i)) =
        shift (∑ i,t i) (C+∑ i,(t i:k) • L i) := by
  obtain ⟨v,hv⟩ := original_CF_even_singleton_total_affine31 A o P j x
  obtain ⟨C,L,hCL⟩ := actual_colour_constant_and_slopes31 (k:=k) j v
  exact ⟨C,L,fun t => (hv t).trans (congrArg (shift (∑ i,t i)) (hCL t))⟩


/-- Transport only a finite indexing function, before elaborating any
formulae involving the huge graded-algebra representatives. -/
private theorem actual_tabulated_words_ind31 {S : Type} (T : (p:ℕ)→(Fin p→S)→Prop)
    (h : ∀ w : List S,T w.length w.get) (n : ℕ) (a : Fin n→S) : T n a := by
  let F : (Σ p,Fin p→S) → Prop := fun z=>T z.1 z.2
  have eq : (⟨(List.ofFn a).length,(List.ofFn a).get⟩ : Σ p, Fin p→S)=⟨n,a⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨n,a⟩
  exact Eq.mp (congrArg F eq) (h (List.ofFn a))

private theorem true_whole_halved_on_indexed_word31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I)
    {n : ℕ} (u : Fin n→E P)
    (C : E P→₀ k) (L : Fin n→(E P→₀ k))
    (ht : ∀ t : Fin n→ℤ,Unsuspend.component A o P [j] (List.ofFn fun i => ((u i).1,t i))=
      shift (∑ i,t i) (C+∑ i,(t i:k) • L i)) :
    physicalOddCF31 A o P [j] (List.ofFn u) =
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun s:P.S=>(P.size s:ℤ)) (List.ofFn u)) •
      shift (∑ i,(u i).2) (double (C+∑ i,(((u i).2:k)/2) • L i)) := by
  let T (p : ℕ) (a : Fin p→E P) : Prop :=
    ∀ (C : E P→₀ k) (L : Fin p→(E P→₀ k)),
       (∀ t : Fin p→ℤ,Unsuspend.component A o P [j] (List.ofFn fun i => ((a i).1,t i))=
        shift (∑ i,t i) (C+∑ i,(t i:k) • L i)) →
       physicalOddCF31 A o P [j] (List.ofFn a)=
        Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun s:P.S=>(P.size s:ℤ)) (List.ofFn a)) •
        shift (∑ i,(a i).2) (double (C+∑ i,(((a i).2:k)/2) • L i))
  have one (w : List (E P)) : T w.length w.get := by
    dsimp only [T]
    intro B D ev
    rw [List.ofFn_get]
    have s : (∑ i : Fin w.length,(w.get i).2)=(w.map Prod.snd).sum := by
      have re : (List.ofFn fun i : Fin w.length => (w.get i).2)=w.map Prod.snd :=
        (List.ofFn_comp' w.get Prod.snd).trans (congrArg (List.map Prod.snd) (List.ofFn_get w))
      exact (Fin.sum_ofFn _).symm.trans (congrArg List.sum re)
    rw [s]
    exact genuine_whole_graph_half_recenter31 A o P j w B D ev
  exact actual_tabulated_words_ind31 T one n u C L ht

/-- The same actual intercept and slopes work for the even source over all
integer periods and the odd Clifford source over ALL parities. They are
chosen before b and before t, never separately for different periods. -/
theorem original_genuine_singleton_odd_even_common_affine31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I)
    {m : ℕ} (x : Fin m→P.S) :
    ∃ (C : E P→₀ k) (L : Fin m→(E P→₀ k)),
      (∀ t : Fin m→ℤ,Unsuspend.component A o P [j] (List.ofFn fun i => (x i,t i))=
        shift (∑ i,t i) (C+∑ i,(t i:k) • L i)) ∧
      (∀ b : Fin m→ℤ,physicalOddCF31 A o P [j] (List.ofFn fun i => (x i,b i))=
        Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun s:P.S=>(P.size s:ℤ))
          (List.ofFn fun i => (x i,b i))) •
        shift (∑ i,b i) (double (C+∑ i,((b i:k)/2) • L i))) := by
  obtain ⟨C,L,even⟩ := original_CF_even_singleton_cl_affine31 A o P j x
  refine ⟨C,L,even,?_⟩
  intro b
  exact true_whole_halved_on_indexed_word31 A o P j (fun i => (x i,b i)) C L even

#print axioms original_genuine_singleton_odd_even_common_affine31

#print axioms original_CF_even_singleton_cl_affine31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
