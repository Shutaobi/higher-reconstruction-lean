import HigherReconstruction.PaperJoins.Sec031TrueOriginalUniformPBWSupportOnAllLaurentRows
import HigherReconstruction.PaperJoins.Sec031OriginalPhysicalHalfGridForEveryRawCoefficient
import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive
import HigherReconstruction.PaperJoins.Sec031ActualOrdinaryBraceNormalizedOnAllOriginalCuts
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow





/-- Full exterior coefficient of a finite vector with a known common
Fourier tag. This does not claim injectivity of arbitrary forget. -/
theorem original_forget_reads_only_live_tag31 {F S : Type} [Field F]
    (v : S×ℤ →₀F) (a : S) (tag : ℤ)
    (tags : ∀ x∈v.support,x.2=tag) :
    HigherReconstruction.Characteristic.Unfold.forget v a=v (a,tag) := by
  classical
  let embed := Finsupp.lmapDomain F F (fun b : S => (b,tag))
  have whole : embed (HigherReconstruction.Characteristic.Unfold.forget v)=v := by
    conv_lhs => rw [←Finsupp.sum_single v,map_finsuppSum,map_finsuppSum]
    conv_rhs => rw [←Finsupp.sum_single v]
    apply Finsupp.sum_congr
    rintro ⟨b,t⟩ h
    have ht : t=tag := tags _ h
    rw [forget_single]
    change Finsupp.mapDomain (fun b:S=>(b,tag)) (Finsupp.single b _) = _
    rw [Finsupp.mapDomain_single,ht]
  have eval (v : S→₀F) : embed v (a,tag)=v a := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add,Finsupp.add_apply,hv,hw]
    | single b r =>
      change Finsupp.mapDomain (fun b:S=>(b,tag)) (Finsupp.single b r) (a,tag)=_
      rw [Finsupp.mapDomain_single]
      by_cases e : b=a
      · subst b; simp
      · have ne : (b,tag)≠(a,tag) := fun h=>e (congrArg Prod.fst h)
        simp only [Finsupp.single_apply,if_neg ne,if_neg e]
  exact (eval _).symm.trans (congrArg (fun q : S×ℤ→₀ F => q (a,tag)) whole)

/-- The original true coefficient vector at ANY actual mixed word equals
one finite vector interpolation of the corresponding original even row.
The ONLY polynomial premise reads the even graph; the odd side is not
assumed polynomial, and the two ordinary crossing signs demonstrably cancel. -/
theorem actual_odd_CF_normalized_vector_equals_canonical_even_grid31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) (w : List (E P))
    (poly : ∀ a : P.S, ∃ p : MvPolynomial (Fin w.length) k,
      p.totalDegree≤2*(n-1)+w.length ∧ ∀ t : Fin w.length→ℤ,
        Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((w.get i).1,t i))
          (a,(∑ j,(X j).r)+∑ i,t i)=MvPolynomial.eval (fun i=>(t i:k)) p) :
    normalReadClifford31 P.g (physicalOddCF31 A o P (List.ofFn X)) w=
      original_grid_vector_extension31 (2*(n-1)+w.length)
        (fun t=>HigherReconstruction.Characteristic.Unfold.forget
          (Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((w.get i).1,t i))))
        (fun i=>((w.get i).2:k)/2) := by
  classical
  let r := ∑ j,(X j).r
  let d := 2*(n-1)+w.length
  let F (t : Fin w.length→ℤ) := HigherReconstruction.Characteristic.Unfold.forget
    (Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((w.get i).1,t i)))
  let word (t : Fin w.length→ℤ) := List.ofFn fun i=>((w.get i).1,t i)
  let zc := fun i : Fin w.length=>((w.get i).2:k)/2
  let U := physicalOddCF31 A o P (List.ofFn X)
  have periodEven (t : Fin w.length→ℤ) : ((word t).map Prod.snd).sum=∑ i,t i := by
    have same := List.ofFn_comp' (fun i : Fin w.length=>((w.get i).1,t i)) Prod.snd
    exact (congrArg List.sum same.symm).trans (Fin.sum_ofFn t)
  have coordinate (a : P.S) (t : Fin w.length→ℤ) :
      F t a=Unsuspend.component A o P (List.ofFn X) (word t) (a,r+∑ i,t i) := by
    apply original_forget_reads_only_live_tag31
    intro x hx
    have v := NativePolynomialPost31.component_period_pos31 A o P hn X (word t) x hx
    rw [periodEven] at v
    exact v
  have tg : (fun s:P.S=>P.g s+1)=(fun s=>(P.size s:ℤ)) := by
    funext s
    simp [Palette.g]
  ext a
  obtain ⟨p,deg,read⟩ := poly a
  have hgrid := original_grid_vector_extension_reads_true_polynomial31 d F zc a p
    (fun i=>(MvPolynomial.degreeOf_le_totalDegree p i).trans deg)
    (fun v=>by
      rw [coordinate]
      simpa only [Int.cast_natCast] using read (fun i=>(v i).val))
  have odd := genuine_CF_raw_coefficient_on_every_actual_half_grid31 A o P (List.ofFn X) w
    (a,r) p (by simpa using deg) read
  have oneTag : HigherReconstruction.Characteristic.Unfold.forget (U w) a=
      U w (a,2*r+(w.map Prod.snd).sum) := by
    apply original_forget_reads_only_live_tag31
    intro x hx
    have e := original_odd_all_physical_exact_Fourier_tag31 A o P hn X w x hx
    simpa only [r,add_comm (2*∑ i,(X i).r) ((w.map Prod.snd).sum)] using e
  change (koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true (fun a=>P.g a+1) w) •
      HigherReconstruction.Characteristic.Unfold.forget (U w)) a = original_grid_vector_extension31 d F zc a
  rw [tg,Finsupp.smul_apply,oneTag]
  change koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true (fun a=>(P.size a:ℤ)) w) *
      physicalOddCF31 A o P (List.ofFn X) w (a,2*r+(w.map Prod.snd).sum)=_
  let e:=HigherReconstruction.Characteristic.Unfold.cross true (fun a:P.S=>(P.size a:ℤ)) w
  have ss : koszulSign k e*Weight.χ k e=1 := Weight.sign_square _
  rw [odd,←mul_assoc,ss,one_mul]
  exact hgrid.symm

#print axioms actual_odd_CF_normalized_vector_equals_canonical_even_grid31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
