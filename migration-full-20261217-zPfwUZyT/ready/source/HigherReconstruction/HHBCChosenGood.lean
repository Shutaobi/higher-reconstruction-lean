import HigherReconstruction.DiagonalSelectedFullUnits
/-! The serialized Good witness is the matrix of the *chosen*
unary projection, not a fresh choice from bijectivity. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open scoped Classical
universe u w
variable {k : Type u} [Field k] {I : Type w} [Fintype I]
  {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}
set_option maxHeartbeats 1000000

abbrev KoszulC (b : I → P k I) := (HExt.model b false).c

/-- The literal section and projection of the prescribed contraction.
Here only its restriction to cycles is needed in the displayed homotopy.
The section columns are exactly those of the given strict Taylor map. -/
structure ChosenContraction (b : I → P k I) (F : Rows k I (Sigma J)) where
  sec : ∀ n, (J n → k) →ₗ[k] cycles (KoszulC b) n
  proj : ∀ n, (KoszulC b).X n →ₗ[k] (J n → k)
  primitive : ∀ n, cycles (KoszulC b) (n+1) →ₗ[k] (KoszulC b).X n
  forward : ∀ n j, into b false n (sec n (Pi.single j 1)).val = F [⟨n,j⟩]
  kills : ∀ n x, proj (n+1) ((KoszulC b).d n x) = 0
  retract : ∀ n x, proj n (sec n x).val = x
  correction : ∀ n (x : cycles (KoszulC b) (n+1)),
    (KoszulC b).d n (primitive n x) = (sec (n+1) (proj (n+1) x.val)).val - x.val

namespace ChosenContraction
variable (D : ChosenContraction b F)

def onH (n : ℤ) : H (KoszulC b) n →ₗ[k] (J n → k) :=
  (exacts (KoszulC b) n).liftQ ((D.proj n).comp (cycles (KoszulC b) n).subtype) (by
    intro x hx
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, n = j+1 := ⟨n-1,by omega⟩
    change x.val ∈ boundaries (KoszulC b) (j+1) at hx
    obtain ⟨y,hy⟩ := (boundary_at _).mp hx
    change D.proj (j+1) x.val = 0
    rw [← hy,D.kills])

theorem forwardClass (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (n : ℤ) :
    t.onClasses hm n = (cls (KoszulC b) n).comp (D.sec n) := by
  have e (j : J n) : (t.cycle_exists hm n j).choose = D.sec n (Pi.single j 1) := by
    apply Subtype.ext
    apply into_inj b false n
    rw [(t.cycle_exists hm n j).choose_spec,D.forward]
  apply LinearMap.ext
  intro x
  have h (j : J n) : t.image hm n j = cls (KoszulC b) n (D.sec n (Pi.single j 1)) :=
    congrArg _ (e j)
  change (∑ j, x j • t.image hm n j) = ((cls (KoszulC b) n).comp (D.sec n)) x
  have sum : (∑ j, x j • (Pi.single j (1:k) : J n → k)) = x := by
    funext i
    simp [Pi.single_apply]
  conv_rhs => rw [← sum]
  simp [h]

omit [∀ n, Fintype (J n)] in
theorem left (n : ℤ) (x : J n → k) :
    D.onH n (cls (KoszulC b) n (D.sec n x)) = x := D.retract n x

omit [∀ n, Fintype (J n)] in
theorem right (n : ℤ) (x : H (KoszulC b) n) :
    cls (KoszulC b) n (D.sec n (D.onH n x)) = x := by
  obtain ⟨x,rfl⟩ := (exacts (KoszulC b) n).mkQ_surjective x
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, n = j+1 := ⟨n-1,by omega⟩
  apply (cls_eq _ _).mpr
  exact (boundary_at _).mpr ⟨D.primitive j x,D.correction j x⟩

def chosenWitness (clean : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    Witness k I false J :=
  fun n => LinearMap.toMatrix' ((D.onH n).comp (coords clean false n).symm.toLinearMap)

theorem good (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (clean : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    Good false F (D.chosenWitness clean) := by
  intro n
  have e : Matrix.toLin' (entry false F n) =
      (coords clean false n).toLinearMap.comp (t.onClasses hm n) := by
    have v : (fun i j => coords clean false n (t.image hm n j) i : Matrix _ _ k) =
        entry false F n := Matrix.ext fun i j => t.image_coord hm clean n j i
    rw [← v,← family_matrix,Matrix.toLin'_toMatrix']
    rfl
  constructor
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,chosenWitness,Matrix.toLin'_toMatrix',e,D.forwardClass t hm]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      LinearMap.id_apply]
    exact D.left n x
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,chosenWitness,Matrix.toLin'_toMatrix',e,D.forwardClass t hm]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.id_apply]
    rw [D.right,LinearEquiv.apply_symm_apply]

def side (f : P k I) (clean : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    SideData k I false J := ⟨f,b,F,D.chosenWitness clean⟩

theorem full (f : P k I) (clean : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    (sp : Splits f b) (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m) :
    (D.side f clean).FullValid m := ⟨sp,clean,t,D.good t hm clean⟩

theorem full_unit (f : P k I) (clean : ∀ i, MvPowerSeries.constantCoeff (b i) = 0)
    (sp : Splits f b) (t : Taylor b false (susp J) m F) (hm : Minimal (susp J) m)
    (u : Sigma J) (hu : UnitRows u F) :
    (D.side f clean).FullValid m ∧ UnitRows u (D.side f clean).out :=
  ⟨D.full f clean sp t hm,hu⟩

#print axioms forwardClass
#print axioms good
#print axioms full_unit
end ChosenContraction
end HigherReconstruction.ContactDescent.Small.SideData
end
