import HigherReconstruction.D5GeoCechMarkedSpecialize

/-! Evaluate the actual central End column at the unit of the marked free
summand, and pair it with the specified marked projection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {S X A : Type u} [CommRing S] [AddCommGroup X] [Module S X]
  [AddCommGroup A] [Module S A]
variable (j₀ : S →ₗ[S] X) (p₀ : X →ₗ[S] S) (j : A →ₗ[S] X) (p : X →ₗ[S] A)
variable (hp₀ : p₀.comp j₀ = LinearMap.id) (hp : p.comp j = LinearMap.id)

def columnEvaluate : fixed (R:=S) (j.comp p) (j₀.comp p₀) →ₗ[S] A :=
  { toFun := fun x => p (x.val (j₀ 1))
    map_add' := fun x y => map_add p (x.val (j₀ 1)) (y.val (j₀ 1))
    map_smul' := fun r x => map_smul p r (x.val (j₀ 1)) }

private def fill (a : A) : X →ₗ[S] X where
  toFun x := p₀ x • j a
  map_add' x y := by rw [map_add,add_smul]
  map_smul' r x := by rw [map_smul,smul_eq_mul,mul_smul]; rfl

include hp₀ hp in
theorem fill_fixed (a : A) : fill p₀ j a ∈ fixed (R:=S) (j.comp p) (j₀.comp p₀) := by
  apply (mem_fixed _ _ _).mpr
  ext x
  change j (p (p₀ (j₀ (p₀ x)) • j a)) = p₀ x • j a
  have h₀ := DFunLike.congr_fun hp₀ (p₀ x)
  have h := DFunLike.congr_fun hp a
  change p₀ (j₀ (p₀ x)) = p₀ x at h₀
  change p (j a) = a at h
  rw [h₀,map_smul,h,map_smul]

include hp₀ hp in
theorem columnEvaluate_bijective : Function.Bijective (columnEvaluate j₀ p₀ j p) := by
  have roundtrip (x : fixed (R:=S) (j.comp p) (j₀.comp p₀)) :
      fill p₀ j (columnEvaluate j₀ p₀ j p x) = x.val := by
    ext y
    have e := DFunLike.congr_fun ((mem_fixed _ _ _).mp x.property) y
    change j (p (x.val (j₀ (p₀ y)))) = x.val y at e
    rw [show j₀ (p₀ y) = p₀ y • j₀ 1 by
      rw [← map_smul]; simp, map_smul,map_smul,map_smul] at e
    exact e
  constructor
  · intro x y h
    apply Subtype.ext
    rw [←roundtrip x,←roundtrip y,h]
  · intro a
    refine ⟨⟨fill p₀ j a,fill_fixed j₀ p₀ j p hp₀ hp a⟩,?_⟩
    change p (p₀ (j₀ 1) • j a) = a
    have h₀ := DFunLike.congr_fun hp₀ (1:S)
    have h := DFunLike.congr_fun hp a
    change p₀ (j₀ 1) = 1 at h₀
    change p (j a) = a at h
    rw [h₀,one_smul,h]

def columnFrame : fixed (R:=S) (j.comp p) (j₀.comp p₀) ≃ₗ[S] A :=
  LinearEquiv.ofBijective _ (columnEvaluate_bijective j₀ p₀ j p hp₀ hp)

#print axioms columnFrame
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
