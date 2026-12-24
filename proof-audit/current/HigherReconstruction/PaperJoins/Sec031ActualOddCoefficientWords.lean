import HigherReconstruction.PaperJoins.Sec031NativeExteriorPeriodAffineFunctions
import HigherReconstruction.PaperJoins.Sec031NativeExteriorDetectsOriginalQTwo
import HigherReconstruction.PaperJoins.Sec031GenuineOddAndEvenSingletonAllExponentsCommonAffineFormula
import HigherReconstruction.PaperJoins.Sec031ActualOrdinaryBraceNormalizedOnAllOriginalCuts
import HigherReconstruction.PaperJoins.Sec031ActualMergedCliffordSlotAndNormalizedInsertionSign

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

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow


section ActualCoefficientWords
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K] {m : ℕ}

def unchargedOriginalPBWProduct31 (P : Palette k I) : List P.S → (P.S→₀ k)
  | [x,y] => P.times x y
  | _ => 0

theorem genuine_original_mu_reduced_on_every_word31 (P : Palette k I) (w : List (E P)) :
    normalReadClifford31 P.g (actualOrdinaryOddProduct31 P) w =
      unchargedOriginalPBWProduct31 P (w.map Prod.fst) := by
  match w with
  | [] | [_] | _::_::_::_ =>
    simp [normalReadClifford31,actualOrdinaryOddProduct31,unchargedOriginalPBWProduct31]
  | [(x,b),(y,c)] =>
    have cx : HigherReconstruction.Characteristic.Unfold.cross true (fun i=>P.g i+1)
        [(x,b),(y,c)] = b*(P.g y+1) := by
      simp [HigherReconstruction.Characteristic.Unfold.cross,step,origin,degree]
    rw [normalReadClifford31,cx,original_clifford_times_coefficients31,← mul_smul,
        show koszulSign k (b*(P.g y+1))*koszulSign k (b*(P.g y+1))=1 from Weight.sign_square _,
        one_smul]
    rfl

theorem original_clifford_multiplication_actual_cut_rates31 (P : Palette k I) :
    NativeCutRates31 P.g 1 0 (actualOrdinaryOddProduct31 P) := by
  classical
  intro w z hz
  match w with
  | [] | [_] | _::_::_::_ => simp [actualOrdinaryOddProduct31] at hz
  | [(x,b),(y,c)] =>
    have eq : actualOrdinaryOddProduct31 P [(x,b),(y,c)] =
        koszulSign k (b*(P.g y+1)) • shift (b+c) (double (P.basic.repr (x.val*y.val))) := by
      change P.odd.repr (P.odd (x,b)*P.odd (y,c)) = _
      rw [P.odd_eq,P.odd_eq,side_mul _ _ _ _ _ (P.repr_sign y),map_smul,P.odd_translate]
    rw [eq] at hz
    have ht := Finsupp.support_smul hz
    change z∈(Finsupp.mapDomain (fun a:E P=>(a.1,a.2+(b+c))) (double (P.basic.repr (x.val*y.val)))).support at ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
    change a∈(Finsupp.mapDomain (fun t:E P=>(t.1,2*t.2)) (P.basic.repr (x.val*y.val))).support at ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    have tag := P.product_zero x y s hs
    have ext := P.product_order x y s hs
    constructor
    · simp [charge,step,tag]
    · simp [origin,degree,Palette.g,ext]

theorem genuine_odd_singleton_reduced_on_affine_period_word31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    (fun b=>normalReadClifford31 P.g (physicalOddCF31 A o P [j])
      (nativeEvaluatePeriodWord31 w b)) ∈ truePeriodAffine31 k (P.S→₀ k) m := by
  classical
  induction w using List.ofFnRec with
  | h n a =>
    obtain ⟨C,L,_,hp⟩ := original_genuine_singleton_odd_even_common_affine31 A o P j (fun i=>(a i).1)
    let pi : (E P →₀ k) →ₗ[k] (P.S →₀ k) := HigherReconstruction.Characteristic.Unfold.forget
    have g := funext (show ∀i:P.S,P.g i+1=(P.size i:ℤ) by
      intro i
      simp [Palette.g])
    have ev (b : Fin m→ℤ) :
        normalReadClifford31 P.g (physicalOddCF31 A o P [j]) (nativeEvaluatePeriodWord31 (List.ofFn a) b) =
        pi C + ∑ i,(((a i).2 b:k)/2) • pi (L i) := by
      let t (i:Fin n) := (a i).2 b
      let z (i:Fin n) : E P := ((a i).1,t i)
      change koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true (fun v=>P.g v+1)
        ((List.ofFn a).map (fun u=>(u.1,u.2 b)))) •
        pi (physicalOddCF31 A o P [j] ((List.ofFn a).map (fun u=>(u.1,u.2 b))))=_
      rw [List.map_ofFn,g]
      change Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun v:P.S=>(P.size v:ℤ))
        (List.ofFn z)) • pi (physicalOddCF31 A o P [j] (List.ofFn z)) = _
      have h := hp t
      change physicalOddCF31 A o P [j] (List.ofFn z) = _ at h
      rw [h,map_smul pi,←mul_smul,Weight.sign_square,one_smul]
      change HigherReconstruction.Characteristic.Unfold.forget (shift _ (double _))=_
      rw [forget_original_shift_double31,map_add,map_sum]
      simp only [map_smul]
      rfl
    have one (i : Fin n) : (fun b:Fin m→ℤ=>(((a i).2 b:k)/2) • pi (L i)) ∈
        truePeriodAffine31 k (P.S→₀ k) m :=
      true_period_affine_scalar_times_unit31 _ (hw (a i) (List.mem_ofFn.mpr ⟨i,rfl⟩)) _
    have s := true_period_affine_sum31 Finset.univ
      (fun i b=>(((a i).2 b:k)/2) • pi (L i)) (fun i _=>one i)
    rw [show (fun b=>normalReadClifford31 P.g (physicalOddCF31 A o P [j])
        (nativeEvaluatePeriodWord31 (List.ofFn a) b)) =
        (fun _ : Fin m→ℤ=>pi C) + (fun b=>∑ i,(((a i).2 b:k)/2) • pi (L i)) by
          funext b; exact ev b]
    exact (truePeriodAffine31 k (P.S→₀ k) m).add_mem (true_period_affine_const31 _) s

#print axioms genuine_odd_singleton_reduced_on_affine_period_word31
#print axioms original_clifford_multiplication_actual_cut_rates31
end ActualCoefficientWords

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
