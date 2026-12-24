import HigherReconstruction.PaperJoins.Sec031OriginalTrueAllDegreeShiftedHalfGrid
import HigherReconstruction.PaperJoins.Sec031GenuineOddAndEvenSingletonAllExponentsCommonAffineFormula

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open scoped Classical BigOperators
universe u

/-- Recover the coefficient of the actual recentered Fourier shift. No
finite common output support or vector-polynomial lift is assumed. -/
private theorem native_read_half_grid_output_coeff31 {k S : Type} [Field k]
    (tot s : ℤ) (u : S×ℤ →₀ k) (z : S×ℤ) :
    (Finsupp.lmapDomain k k (fun q : S×ℤ => (q.1,2*q.2+tot-2*s)) u)
      (z.1,2*z.2+tot)=u (z.1,z.2+s) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,Finsupp.add_apply,ha,hb]
  | single a b =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    by_cases e : a=(z.1,z.2+s)
    · subst a
      have same : (z.1,2*(z.2+s)+tot-2*s)=(z.1,2*z.2+tot) := by
        apply Prod.ext
        · rfl
        · dsimp only; ring
      simp [same]
    · have n : (a.1,2*a.2+tot-2*s)≠(z.1,2*z.2+tot) := by
        intro h
        apply e
        have f := congrArg Prod.fst h
        have q := congrArg Prod.snd h
        apply Prod.ext
        · exact f
        · dsimp only at q ⊢
          omega
      simp only [Finsupp.single_apply,if_neg n,if_neg e]

/-- For an *actual* coefficient of the original even (9), its ordinary
raw-polynomial total-degree certificate forces the same coefficient of
the actual original odd (9) to be evaluation at the half-ground periods.
No polynomial is assumed for the odd side and there is no arity-one shortcut.
Output z is measured after subtracting the sum of ground exponents. -/
theorem genuine_positive_CF_raw_coefficient_on_mixed_actual_half_grid31
    {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (X : List (Weight.Key I)) (w : List (E P)) (z : E P)
    (mixed : ¬∀a∈w,a.2%2=0)
    (p : MvPolynomial (Fin w.length) k)
    (deg : p.totalDegree≤2*(X.length-1)+w.length)
    (read : ∀ t : Fin w.length→ℤ,
      Unsuspend.component A o P X (List.ofFn fun i=>((w.get i).1,t i)) (z.1,z.2+∑ i,t i)=
        MvPolynomial.eval (fun i=>(t i:k)) p) :
    (physicalOddCF31 A o P X w) (z.1,2*z.2+(w.map Prod.snd).sum)=
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun x:P.S => (P.size x:ℤ)) w)*
        MvPolynomial.eval (fun i=>((w.get i).2:k)/2) p := by
  classical
  let d := 2*(X.length-1)+w.length
  let b := fun i : Fin w.length => (w.get i).2
  let t := fun (v : Fin w.length→Fin (d+1)) (i : Fin w.length) => b i/2+((v i).val:ℤ)
  let W := fun v : Fin w.length→Fin (d+1) =>
    ∏ i,graphNodeWeight31 d (v i) (((b i%2:ℤ):k)/2)
  let tot := (w.map Prod.snd).sum
  let sx := Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun x:P.S => (P.size x:ℤ)) w)
  have sample (v : Fin w.length→Fin (d+1)) :
      (Finsupp.lmapDomain k k (fun q : E P => (q.1,2*q.2+tot-2*(∑ i,t v i)))
        (Unsuspend.component A o P X (List.ofFn fun i=>((w.get i).1,t v i)))) (z.1,2*z.2+tot)=
          MvPolynomial.eval (fun i=>(t v i:k)) p := by
    exact (native_read_half_grid_output_coeff31 tot (∑ i,t v i)
      (Unsuspend.component A o P X (List.ofFn fun i=>((w.get i).1,t v i))) z).trans (read (t v))
  unfold physicalOddCF31
  dsimp only
  rw [if_neg mixed]
  change (sx • (∑ v,W v • (Finsupp.lmapDomain k k (fun q : E P=> (q.1,2*q.2+tot-2*(∑ i,t v i)))
        (Unsuspend.component A o P X (List.ofFn fun i=>((w.get i).1,t v i)))))) (z.1,2*z.2+tot)=_
  simp only [Finsupp.smul_apply,Finsupp.finset_sum_apply,smul_eq_mul,sample]
  exact congrArg (fun x : k => sx*x) (original_all_degree_raw_polynomial_at_actual_half_grid31 d p deg b)


private theorem native_even_word_cross_for_polynomial31 {S : Type} (d : S→ℤ) (w : List (S×ℤ))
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

/-- All original source arities and *every* ground word. The even shortcut
and the real mixed half-grid give the very same pointwise polynomial law.
No finite common support over varying field arguments is needed. -/
theorem genuine_CF_raw_coefficient_on_every_actual_half_grid31
    {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {K : Type u} [Field K] [LinearOrder K]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (X : List (Weight.Key I)) (w : List (E P)) (z : E P)
    (p : MvPolynomial (Fin w.length) k) (deg : p.totalDegree≤2*(X.length-1)+w.length)
    (read : ∀ t : Fin w.length→ℤ,
      Unsuspend.component A o P X (List.ofFn fun i=>((w.get i).1,t i)) (z.1,z.2+∑ i,t i)=
        MvPolynomial.eval (fun i=>(t i:k)) p) :
    (physicalOddCF31 A o P X w) (z.1,2*z.2+(w.map Prod.snd).sum)=
      Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun x:P.S => (P.size x:ℤ)) w)*
        MvPolynomial.eval (fun i=>((w.get i).2:k)/2) p := by
  classical
  by_cases even : ∀ a∈w,a.2%2=0
  · let t := fun i : Fin w.length => (w.get i).2/2
    let H := fun a : E P => (a.1,a.2/2)
    let tot := (w.map Prod.snd).sum
    have twiceT (i : Fin w.length) : 2*t i=(w.get i).2 := by
      have e := even (w.get i) (List.get_mem w i)
      dsimp only [t]
      omega
    have divT (i : Fin w.length) : (t i:k)=((w.get i).2:k)/2 := by
      apply (eq_div_iff (by norm_num : (2:k)≠0)).mpr
      exact_mod_cast (show t i*2=(w.get i).2 by rw [mul_comm,twiceT])
    have rep : (List.ofFn fun i=>((w.get i).1,t i))=w.map H :=
      (List.ofFn_comp' w.get H).trans (congrArg (List.map H) (List.ofFn_get w))
    have periods : (List.ofFn fun i : Fin w.length => (w.get i).2)=w.map Prod.snd :=
      (List.ofFn_comp' w.get Prod.snd).trans (congrArg (List.map Prod.snd) (List.ofFn_get w))
    have total : 2*(∑ i,t i)=tot := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ i : Fin w.length,(w.get i).2 := Finset.sum_congr rfl (fun i _=>twiceT i)
        _ = _ := (Fin.sum_ofFn _).symm.trans (congrArg List.sum periods)
    obtain ⟨r,hr⟩ := native_even_word_cross_for_polynomial31 (fun x:P.S=>(P.size x:ℤ)) w even
    have signOne : Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
        (fun x:P.S=>(P.size x:ℤ)) w)=1 := by
      rw [hr]
      simpa only [mul_one] using (HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.sign_pair (k:=k) r 1)
    have eqfun : (fun q : E P => (q.1,2*q.2+tot-2*(∑ i,t i)))=(fun q : E P => (q.1,2*q.2)) := by
      funext q
      apply Prod.ext
      · rfl
      · dsimp only
        omega
    have ke := native_read_half_grid_output_coeff31 tot (∑ i,t i) (Unsuspend.component A o P X (w.map H)) z
    rw [eqfun] at ke
    have hv := read t
    rw [rep] at hv
    simp_rw [divT] at hv
    unfold physicalOddCF31
    dsimp only
    rw [if_pos even,signOne,one_mul]
    exact ke.trans hv
  · exact genuine_positive_CF_raw_coefficient_on_mixed_actual_half_grid31 A o P X w z even p deg read

#print axioms genuine_CF_raw_coefficient_on_every_actual_half_grid31

#print axioms genuine_positive_CF_raw_coefficient_on_mixed_actual_half_grid31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
