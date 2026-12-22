import HigherReconstruction.DiagonalBRTVActualBoundedAcyclicSections31

/-! The explicit degree −1 contracting homotopy of the original
underlying acyclic bounded projective complex, with both casts read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R] (X : BoundedCoh R)
variable (h : Acyclic X.cochain) (hp : ∀ n, Module.Projective R (X.cochain.X n))

def boundedAcyclicCyclesCast31 {i j : ℤ} (e : i=j) :
    boundedAcyclicCycles31 X i →ₗ[R] boundedAcyclicCycles31 X j := by
  subst j
  exact LinearMap.id

theorem boundedAcyclicCyclesCast_cancel_val31 {i j : ℤ} (e : i=j)
    (x : boundedAcyclicCycles31 X j) :
    castComponent X e ((boundedAcyclicCyclesCast31 X e.symm x).val) = x.val := by
  subst j
  rfl

theorem boundedAcyclicSection_cast_cancel31 {i j : ℤ} (e : i=j)
    (x : boundedAcyclicCycles31 X (j+1)) :
    castComponent X e (boundedAcyclicSection31 X h hp i
      (boundedAcyclicCyclesCast31 X (congrArg (fun a : ℤ => a+1) e).symm x)) =
        boundedAcyclicSection31 X h hp j x := by
  subst j
  rfl

theorem boundedAcyclicHomotopy_target31 (n : ℤ) : target n (-1)+1=n := by
  rw [target_eq]
  omega

theorem boundedAcyclicHomotopy_succ_target31 (n : ℤ) : target (n+1) (-1)=n := by
  rw [target_eq]
  omega

def boundedAcyclicHomotopy31 : Homogeneous X X (-1) :=
  fun n => (boundedAcyclicSection31 X h hp (target n (-1))).comp
    ((boundedAcyclicCyclesCast31 X (boundedAcyclicHomotopy_target31 n).symm).comp
      (boundedAcyclicRetract31 X h hp n))

theorem boundedAcyclicHomotopy_d_cast31 (n : ℤ) (x : X.cochain.X n) :
    castComponent X (boundedAcyclicHomotopy_target31 n) (X.cochain.d (target n (-1))
      (boundedAcyclicHomotopy31 X h hp n x)) = (boundedAcyclicRetract31 X h hp n x).val := by
  let m := target n (-1)
  let e : m+1=n := boundedAcyclicHomotopy_target31 n
  let z := boundedAcyclicRetract31 X h hp n x
  let w := boundedAcyclicCyclesCast31 X e.symm z
  change castComponent X e (X.cochain.d m (boundedAcyclicSection31 X h hp m w)) = z.val
  have hw := congrArg Subtype.val (LinearMap.congr_fun (boundedAcyclicSection_right31 X h hp m) w)
  change X.cochain.d m (boundedAcyclicSection31 X h hp m w) = w.val at hw
  rw [hw]
  exact boundedAcyclicCyclesCast_cancel_val31 X e z

theorem boundedAcyclicHomotopy_succ_cast31 (n : ℤ) (x : X.cochain.X (n+1)) :
    castComponent X (boundedAcyclicHomotopy_succ_target31 n)
      (boundedAcyclicHomotopy31 X h hp (n+1) x) =
        boundedAcyclicSection31 X h hp n (boundedAcyclicRetract31 X h hp (n+1) x) :=
  boundedAcyclicSection_cast_cancel31 X h hp (boundedAcyclicHomotopy_succ_target31 n) _

#print axioms boundedAcyclicHomotopy31
#print axioms boundedAcyclicHomotopy_d_cast31
#print axioms boundedAcyclicHomotopy_succ_cast31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
