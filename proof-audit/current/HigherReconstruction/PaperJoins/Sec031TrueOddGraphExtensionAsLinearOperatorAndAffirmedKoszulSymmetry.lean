import HigherReconstruction.PaperJoins.Sec031OriginalAllMixedPBWComponentAndQ2Cut
import HigherReconstruction.OddRoofSymPolynomial
import HigherReconstruction.HHAngularCFApplication
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 800000

/-- The exact integral half-grid evaluation of a single ground word is
a linear map on the *entire* ordinary even cochain. Its matrix depends
on the aerial arity n but not on the aerial labels at all. -/
def originalOddInterpolationReadL31 (P : Palette k I) (n : ℕ) (w : List (E P)) :
    Arrays P →ₗ[k] (E P →₀ k) := by
  classical
  let read (y : List (E P)) : Arrays P →ₗ[k] (E P→₀k) := LinearMap.proj y
  let relabel (p : E P→E P) := Finsupp.lmapDomain k k p
  let weights {d:ℕ} (j : Fin (d+1)) (z : k) :=
    ∏ h : Fin (d+1), if h=j then 1 else (z-(h.val:k))/((j.val:k)-(h.val:k))
  exact if (∀z∈w,z.2%2=0) then
    (relabel (fun z=>(z.1,2*z.2))).comp (read (w.map (fun z=>(z.1,z.2/2))))
  else
    let d:=2*(n-1)+w.length
    let total:ℤ:=(w.map Prod.snd).sum
    Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true (fun a:P.S=>(P.size a:ℤ)) w) •
      ∑v : Fin w.length→Fin (d+1),
        let t := fun i : Fin w.length=>(w.get i).2/2+((v i).val:ℤ)
        (∏i,weights (v i) ((((w.get i).2%2:ℤ):k)/2)) •
        (relabel (fun z=>(z.1,2*z.2+total-2*(∑i,t i)))).comp
          (read (List.ofFn fun i : Fin w.length=>((w.get i).1,t i)))

/-- The actual linear map into Arrays P; this uses no bound/coefficient certificate
on the cochain fed to it. All sums are finite at every real ground word. -/
def originalOddIntegralExtensionL31 (P : Palette k I) (n : ℕ) : Module.End k (Arrays P) :=
  LinearMap.pi (originalOddInterpolationReadL31 P n)

/-- Exact identification with the prior primary definition, even on mixed
and negative period words, including n=0. -/
theorem original_true_oddCF_is_linear_extension_of_its_even_table31 [CharZero k]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I)) :
    physicalOddCF31 A o P X =
      originalOddIntegralExtensionL31 P X.length (Unsuspend.component A o P X) := by
  classical
  funext w
  change physicalOddCF31 A o P X w=originalOddInterpolationReadL31 P X.length w _
  by_cases h : ∀z∈w,z.2%2=0
  · simp only [physicalOddCF31,originalOddInterpolationReadL31,if_pos h,LinearMap.comp_apply,LinearMap.proj_apply]
    rfl
  · simp only [physicalOddCF31,originalOddInterpolationReadL31,if_neg h,LinearMap.smul_apply,
      LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    rfl

/-- Unrestricted original Koszul symmetry on the physical odd coefficients.
The signed adjacent exchange never compares just their even restriction. -/
theorem genuine_odd_full_rows_have_native_graded_source_exchange31 [CharZero k]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (l r : List (Weight.Key I)) (a b : Weight.Key I) :
    physicalOddCF31 A o P (l++a::b::r) =
       Weight.χ k ((Grid.deg a-1)*(Grid.deg b-1)) • physicalOddCF31 A o P (l++b::a::r) := by
  have e : Unsuspend.component A o P (l++a::b::r)=
      Weight.χ k ((Grid.deg a-1)*(Grid.deg b-1)) • Unsuspend.component A o P (l++b::a::r) := by
    simp only [Unsuspend.component,if_neg (show l++a::b::r≠[] by simp),
        if_neg (show l++b::a::r≠[] by simp)]
    exact Grid.Sym.exchange (Unsuspend.row9 o P A.volumes) l r a b
  have len : (l++a::b::r).length=(l++b::a::r).length := by simp
  rw [original_true_oddCF_is_linear_extension_of_its_even_table31,
      original_true_oddCF_is_linear_extension_of_its_even_table31 A o P (l++b::a::r),
      len,e,map_smul]

/-- The graded exchange survives the native odd source suspension on the
target as well. -/
theorem genuine_moved_odd_rows_exchange_on_every_actual_word31 [CharZero k]
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (l r : List (Weight.Key I)) (a b : Weight.Key I) :
    Unsuspend.move (wt true P.g) (physicalOddCF31 A o P (l++a::b::r)) =
      Weight.χ k ((Grid.deg a-1)*(Grid.deg b-1)) •
        Unsuspend.move (wt true P.g) (physicalOddCF31 A o P (l++b::a::r)) := by
  rw [genuine_odd_full_rows_have_native_graded_source_exchange31,map_smul]

#print axioms originalOddIntegralExtensionL31
#print axioms original_true_oddCF_is_linear_extension_of_its_even_table31
#print axioms genuine_odd_full_rows_have_native_graded_source_exchange31
#print axioms genuine_moved_odd_rows_exchange_on_every_actual_word31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
