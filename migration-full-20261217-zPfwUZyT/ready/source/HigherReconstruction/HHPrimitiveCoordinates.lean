import HigherReconstruction.HHPrimitiveCover

/-!
# §4: coordinate form of the top; repeated-label safeguards

The image is the canonical common quotient if a presentation has
redundant labels. The full coordinate Cover is available precisely
with a jointly onto presentation, for instance by joint_onto.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
  HigherReconstruction.Spine.Coefficients HigherReconstruction.Spine.Critical
universe u
variable {k C B A V W : Type u} [Field k] [CommRing C] [Algebra k C] [Ring B]
  [Algebra k B] [Algebra C B] {g : A → ℤ} {u₀ : A}
  [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V]
  [Module C V] [IsScalarTower k C V] [IsScalarTower C B V]
  [AddCommGroup W] [Module k W] [Module B W] [IsScalarTower k B W]

namespace Differential
variable (D : Differential k B g u₀) {p : ℤ}
  (I : Ideal C) [IsNoetherianRing C] [Module.Finite C V]
  [IsAdicComplete I C] [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
  {L : Type*} {Ext : L → Type*} (cmp : D.SimpleComparison p Ext)
  (bound : ∀ i, Subsingleton (Ext i))

include hI cmp bound in
/-- With repeated labels, use the range of π. The sole extra condition
on the prescribed cocycle is membership in this range on every word. -/
theorem lift_range_iff (π : V →ₗ[B] W) (z₀ : cochains k W g u₀ p) :
    (D.d W p z₀ = 0 ∧ ∀ w, z₀.val (word w) ∈ LinearMap.range π) ↔
    ∃ z : cochains k V g u₀ p, post g u₀ p (π.restrictScalars k) z = z₀ ∧ D.d V p z = 0 := by
  constructor
  · rintro ⟨closed,mem⟩
    let P := LinearMap.range π
    have hword : (P.mkQ.restrictScalars k).comp z₀.val = 0 :=
      ext_word fun w => (Submodule.Quotient.mk_eq_zero P).mpr (mem w)
    let φ := z₀.val.codRestrict (P.restrictScalars k)
      (fun w => (Submodule.Quotient.mk_eq_zero P).mp (LinearMap.congr_fun hword w))
    let z : cochains k P g u₀ p :=
      ⟨φ,mem_cochains.mpr fun w hw => Subtype.ext (mem_cochains.mp z₀.property w hw)⟩
    have eq : post g u₀ p (P.subtype.restrictScalars k) z = z₀ :=
      Subtype.ext (LinearMap.ext fun _ => rfl)
    have h : D.d P p z = 0 := by
      apply post_injective g u₀ (p+1) (P.subtype.restrictScalars k) P.injective_subtype
      rw [D.naturality p P.subtype,eq,closed,map_zero]
    obtain ⟨y,hy,dy⟩ := (D.closed_lift_iff π.rangeRestrict π.surjective_rangeRestrict
      I hI cmp bound z).mp h
    refine ⟨y,?_,dy⟩
    exact (congrArg (post g u₀ p (P.subtype.restrictScalars k)) hy).trans eq
  · rintro ⟨y,rfl,dy⟩
    exact ⟨by rw [← D.naturality p π,dy,map_zero], fun w => ⟨y.val (word w),rfl⟩⟩

variable {ι : Type u} {J : ι → Type} {F : ι → Type u}
  [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
  [∀ i, Module B (F i)] [∀ i, IsScalarTower k B (F i)]

abbrev family (k : Type u) [Field k] (F : ι → Type u) [∀ i, AddCommGroup (F i)]
    [∀ i, Module k (F i)] (J : ι → Type) (g : A → ℤ) (u₀ : A) (p : ℤ) :=
  ∀ i, J i → cochains k (F i) g u₀ p

def component (B : Type u) [Ring B] (F : ι → Type u) [∀ i, AddCommGroup (F i)]
    [∀ i, Module B (F i)] (J : ι → Type) (i : ι) (j : J i) :
    (∀ i, J i → F i) →ₗ[B] F i :=
  (LinearMap.proj j : (J i → F i) →ₗ[B] F i).comp
    (LinearMap.proj i : (∀ t, J t → F t) →ₗ[B] (J i → F i))

def unpack (p : ℤ) (π : V →ₗ[B] (∀ i, J i → F i)) :
    cochains k V g u₀ p →+ family k F J g u₀ p where
  toFun z i j := post g u₀ p (((component B F J i j).comp π).restrictScalars k) z
  map_add' x y := funext fun i => funext fun j =>
    (post g u₀ p (((component B F J i j).comp π).restrictScalars k)).map_add x y
  map_zero' := funext fun i => funext fun j =>
    (post g u₀ p (((component B F J i j).comp π).restrictScalars k)).map_zero

theorem unpack_zero (π : V →ₗ[B] (∀ i, J i → F i)) (z : cochains k V g u₀ p) :
    unpack p π z = 0 ↔ post g u₀ p (π.restrictScalars k) z = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    exact funext fun i => funext fun j =>
      LinearMap.congr_fun (congrArg Subtype.val (congrFun (congrFun h i) j)) w
  · intro h
    funext i j
    exact Subtype.ext (LinearMap.ext fun w =>
      congrFun (congrFun (LinearMap.congr_fun (congrArg Subtype.val h) w) i) j)

def coordinateCover (π : V →ₗ[B] (∀ i, J i → F i)) (onto : Function.Surjective π) :
    Cover (family k F J g u₀ p) (family k F J g u₀ (p+1))
      (fun x i j => D.d (F i) p (x i j)) where
  C := cochains k V g u₀ p
  D := cochains k V g u₀ (p+1)
  E := cochains k V g u₀ ((p+1)+1)
  d := D.d V p
  next := D.d V (p+1)
  p := unpack p π
  q := unpack (p+1) π
  onto x := by
    let target : cochains k (∀ i, J i → F i) g u₀ p :=
      ⟨LinearMap.pi (fun i => LinearMap.pi (fun j => (x i j).val)),mem_cochains.mpr fun w hw =>
        funext fun i => funext fun j => mem_cochains.mp (x i j).property w hw⟩
    obtain ⟨z,hz⟩ := post_surjective g u₀ p (π.restrictScalars k) onto target
    refine ⟨z,?_⟩
    funext i j
    exact Subtype.ext (LinearMap.ext fun w =>
      congrFun (congrFun (LinearMap.congr_fun (congrArg Subtype.val hz) w) i) j)
  commutes z := funext fun i => funext fun j =>
    D.naturality p ((component B F J i j).comp π) z
  square := D.sq V p
  kernel_exact y hy dy := by
    obtain ⟨z,hz,dz⟩ := (D.actualCover π onto I hI cmp bound).kernel_exact y
      ((unpack_zero π y).mp hy) dy
    exact ⟨z,(unpack_zero π z).mpr hz,dz⟩

#print axioms lift_range_iff
#print axioms coordinateCover
end Differential
end HigherReconstruction.HHPrimitive

