import HigherReconstruction.HHPrimitiveSequence

/-!
# §4: the connecting homomorphism and both middle exactness statements

On a bimodule map y the connecting morphism is literally the class of
δ(ηy). We compare cohomology via actual k-linear maps, not packages
assuming a long exact sequence, and need no dimension hypotheses.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)

def extension : (Top k M.g q →ₗ[Env k R] X) →ₗ[k] cochains k X M.g M.u (-q) where
  toFun y := eta M deep (y.restrictScalars k)
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

def connectingCycle : (Top k M.g q →ₗ[Env k R] X) →ₗ[k]
    LinearMap.ker ((lower M (actions k R X) minimal deep).d (-q+1)) :=
  (((d M (actions k R X) (-q)).comp (extension deep)).codRestrict (low M X q (-q+1))
    (fun y => below_d_of_bimodule a₁ minimal deep _ y (eta_ev deep _).symm)).codRestrict _
    (fun y => LinearMap.mem_ker.mpr (Subtype.ext (d_sq M (actions k R X) (-q) (extension deep y))))

def connect : (Top k M.g q →ₗ[Env k R] X) →ₗ[k] (lower M (actions k R X) minimal deep).H (-q) :=
  (LinearMap.range ((lower M (actions k R X) minimal deep).boundary (-q))).mkQ.comp
    (connectingCycle a₁ minimal deep)

theorem kernel_connect_iff (y : Top k M.g q →ₗ[Env k R] X) :
    y ∈ LinearMap.ker (connect a₁ minimal deep) ↔
    ∃ v : cochains k X M.g M.u (-q), Below M q v ∧
      d M (actions k R X) (-q) v = d M (actions k R X) (-q) (extension deep y) := by
  rw [LinearMap.mem_ker,connect,LinearMap.comp_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨v,hv⟩ => ⟨v.val,v.property,congrArg (fun z => z.val.val) hv⟩,
    fun ⟨v,hv,e⟩ => ⟨⟨v,hv⟩,Subtype.ext (Subtype.ext e)⟩⟩

theorem eval_connect_exact :
    LinearMap.range (evalCycles (X := X) a₁ minimal deep) =
      LinearMap.ker (connect (X := X) a₁ minimal deep) := by
  ext y
  rw [kernel_connect_iff]
  let D := actions k R X
  have hy : evOne (extension deep y) = y.restrictScalars k := eta_ev deep _
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨extension deep y - z.val, (below_critical _).mpr ?_, ?_⟩
    · rw [evOne_sub,hy,sub_eq_zero]
      exact LinearMap.ext fun x => (LinearMap.congr_fun hz x).symm
    · rw [map_sub,LinearMap.mem_ker.mp z.property,sub_zero]
  · rintro ⟨v,hv,e⟩
    let z : LinearMap.ker (d M D (-q)) :=
      ⟨extension deep y - v,LinearMap.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact e.symm)⟩
    refine ⟨z,LinearMap.ext fun x => ?_⟩
    change evOne (extension deep y - v) x = y x
    rw [evOne_sub,hy,(below_critical _).mp hv,sub_zero]
    rfl

theorem range_onEv (hp : p+1 = -q) :
    LinearMap.range (onEv (X := X) a₁ minimal deep hp) =
    LinearMap.range (evalCycles (X := X) a₁ minimal deep) := by
  have eq : LinearMap.range (onEv (X := X) a₁ minimal deep hp) =
      LinearMap.range (evAt (X := X) a₁ minimal deep hp) := by
    ext y
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ x
      exact ⟨z,hx⟩
    · rintro ⟨z,hz⟩
      exact ⟨(LinearMap.range ((linearBar M (actions k R X)).boundary p)).mkQ z,hz⟩
  rw [eq]
  suffices ∀ t : ℤ, ∀ ht : t = -q, LinearMap.range (evAt (X := X) a₁ minimal deep ht) =
      LinearMap.range (evalCycles (X := X) a₁ minimal deep) from this _ hp
  rintro _ rfl
  rfl

theorem connect_incl_exact :
    LinearMap.range (connect (X := X) a₁ minimal deep) =
    LinearMap.ker ((incl M (actions k R X) minimal deep).onH (-q)) := by
  let D := actions k R X
  ext b
  constructor
  · rintro ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (LinearMap.range ((linearBar M D).boundary (-q))).mkQ
      ((incl M D minimal deep).cycles (-q) (connectingCycle a₁ minimal deep y)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨extension deep y,rfl⟩
  · obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ b
    intro hv
    have h : (LinearMap.range ((linearBar M D).boundary (-q))).mkQ
        ((incl M D minimal deep).cycles (-q) v) = 0 := LinearMap.mem_ker.mp hv
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    change ↥(cochains k X M.g M.u (-q)) at z
    have e : d M D (-q) z = v.val.val := by
      have e' := congrArg Subtype.val hz
      exact e'
    have dz : Below M q (d M D (-q) z) := by rw [e]; exact v.val.property
    let y := asLayer a₁ minimal deep z dz
    have lowdiff : Below M q (extension deep y - z) := by
      rw [below_critical,evOne_sub,sub_eq_zero]
      exact eta_ev deep (y.restrictScalars k)
    refine ⟨y,?_⟩
    rw [← sub_eq_zero,connect,LinearMap.comp_apply,← map_sub,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨_,lowdiff⟩,Subtype.ext (Subtype.ext ?_)⟩
    change d M D (-q) (extension deep y - z) = d M D (-q) (extension deep y) - v.val.val
    rw [map_sub,e]

#print axioms connectingCycle
#print axioms eval_connect_exact
#print axioms range_onEv
#print axioms connect_incl_exact
end HigherReconstruction.HHPrimitive

