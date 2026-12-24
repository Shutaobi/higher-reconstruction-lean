import HigherReconstruction.PaperJoins.Sec031OriginalFirstTaylorFromActualMixedAndCliffordCuts
import HigherReconstruction.HHAngularCFApplication
import HigherReconstruction.PaperJoins.Sec031ActualOriginalCliffordAllSourceGradings
import HigherReconstruction.PaperJoins.Sec031CFOriginalPostMuGroundPeriod

/-! Actual odd first-row grading is a theorem of the named PBW formula, not a
user-supplied input. In fact the same integer degree calculation covers all
physical arities and all integral ground exponents, without imposing A5. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators


section Charge
variable {k S : Type} [Field k]

private def actualOddOutputChargeSpace31 (k S : Type) [Field k] (n : ℤ) :
    Submodule k ((S×ℤ) →₀ k) where
  carrier := {v | ∀ z : S×ℤ, z.2≠n → v z=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy z hz
    simp only [Finsupp.add_apply,hx z hz,hy z hz,add_zero]
  smul_mem' := by
    intro r a ha z hz
    simp only [Finsupp.smul_apply,ha z hz,smul_zero]

private theorem original_half_sample_charge31 (t s h : ℤ) (v : (S×ℤ) →₀ k)
    (hv : ∀ z∈v.support, z.2=h+s) :
    Finsupp.lmapDomain k k (fun z : S×ℤ => (z.1,2*z.2+t-2*s)) v ∈
      actualOddOutputChargeSpace31 k S (t+2*h) := by
  classical
  intro z hz
  by_contra ne
  have e : z∈(Finsupp.mapDomain (fun z : S×ℤ => (z.1,2*z.2+t-2*s)) v).support :=
    Finsupp.mem_support_iff.mpr ne
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support e)
  have r := hv b hb
  apply hz
  dsimp only
  omega

private theorem original_charge_even_word_map31 (w : List (S×ℤ)) (he : ∀ z∈w,z.2%2=0) :
    (w.map Prod.snd).sum=2*(w.map (fun z=>z.2/2)).sum := by
  induction w with
  | nil => simp
  | cons a r ih =>
    have ha := he a (by simp)
    have h := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.sum_cons]
    omega
end Charge

universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

/-- Not just an integral degree or a mod-two symmetry: for every nonempty
original source tuple and every actual Clifford word w, the unprojected odd
output has the single exact Fourier label total(w)+2 Σ r. -/
theorem original_odd_all_physical_exact_Fourier_tag31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) {n : ℕ} (hn : 0<n)
    (X : Fin n→Weight.Key I) (w : List (E P)) (z : E P)
    (hz : z∈(physicalOddCF31 A o P (List.ofFn X) w).support) :
    z.2 = (w.map Prod.snd).sum + 2*(∑ i,(X i).r) := by
  classical
  let h := ∑ i,(X i).r
  let T := (w.map Prod.snd).sum
  let U := Unsuspend.component A o P (List.ofFn X)
  have base (v : List (E P)) (a : E P) (ha : a∈(U v).support) :
      a.2=h+(v.map Prod.snd).sum := NativePolynomialPost31.component_period_pos31 A o P hn X v a ha
  let M := actualOddOutputChargeSpace31 k P.S (T+2*h)
  have bound : physicalOddCF31 A o P (List.ofFn X) w∈M := by
    unfold physicalOddCF31
    dsimp only
    split
    next even =>
      let v := w.map (fun a : E P => (a.1,a.2/2))
      let s := (v.map Prod.snd).sum
      have tup : T=2*s := by
        simpa only [T,s,v,List.map_map,Function.comp_def] using original_charge_even_word_map31 w even
      have e := original_half_sample_charge31 T s h (U v) (base v)
      have tag : (fun a : E P => (a.1,2*a.2+T-2*s)) = (fun a : E P => (a.1,2*a.2)) := by
        funext a
        rw [tup]
        simp
      rw [tag] at e
      exact e
    next _ =>
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro π _
      apply Submodule.smul_mem
      let t (b : Fin w.length) : ℤ := (w.get b).2/2 + ((π b).val:ℤ)
      let v := List.ofFn fun b : Fin w.length => ((w.get b).1,t b)
      have sv : (v.map Prod.snd).sum=∑ i,t i := by
        simp only [v,List.map_ofFn,Function.comp_def,List.sum_ofFn]
      apply original_half_sample_charge31 T (∑ i,t i) h (U v)
      intro a ha
      rw [←sv]
      exact base v a ha
  by_contra ne
  exact (Finsupp.mem_support_iff.mp hz) (bound z ne)

private theorem native_origin_add_ground_arity31 {S : Type} (g : S→ℤ) (w : List (S×ℤ)) :
    origin (fun s => g s+1) w = origin g w+(w.length:ℤ) := by
  induction w with
  | nil => simp [origin,degree]
  | cons a w ih =>
    simp only [origin,degree,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    omega

/-- Both hypotheses needed by the physical cut sign lemma are now theorems
on actual nonzero odd output letters, not selected boundary data. -/
theorem ordinary_cut_normalizing_rates_of_original_odd_singleton31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I) (Y : List (E P))
    (z : E P) (hz : z∈(physicalOddCF31 A o P [j] Y).support) :
    z.2=charge true Y+2*j.r ∧
    P.g z.1+1=origin (fun a => P.g a+1) Y+
      (Weight.deg j.s j.r-(Y.length:ℤ)+1-2*j.r) := by
  have keys : List.ofFn (fun _ : Fin 1 => j)=[j] := by simp [List.ofFn_succ]
  have touch : z∈(physicalOddCF31 A o P (List.ofFn fun _ : Fin 1=>j) Y).support := by
    rwa [keys]
  have fq := original_odd_all_physical_exact_Fourier_tag31 A o P (n:=1) (by decide)
    (fun _ : Fin 1=>j) Y z touch
  simp only [Fin.sum_univ_one] at fq
  have gr := original_physical_odd_all_graded31 A o P [j] Y z hz
  rw [degree_wt] at gr
  simp only [wt,charge,step,one_mul,Grid.index,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    sub_add_cancel] at gr
  constructor
  · simpa [charge,step] using fq
  · rw [native_origin_add_ground_arity31]
    rw [show Grid.deg j = Weight.deg j.s j.r from rfl] at gr
    omega

#print axioms original_odd_all_physical_exact_Fourier_tag31
#print axioms ordinary_cut_normalizing_rates_of_original_odd_singleton31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
