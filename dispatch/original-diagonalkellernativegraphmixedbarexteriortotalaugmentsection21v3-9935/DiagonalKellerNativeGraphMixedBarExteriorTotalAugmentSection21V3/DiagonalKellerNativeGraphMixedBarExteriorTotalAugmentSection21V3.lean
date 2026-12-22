import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugment21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalSection21

/-! The same graded exterior augmentation reads the literal unit
section as the identity. This is the exact arity-zero projection
to the existing 9418 unit section, not a split on a different model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalZeroProject_section21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarExteriorTotalZeroProject21 F a b n
        (nativeKellerMixedBarExteriorTotalSection21 F a b n x) =
      nativeKellerMixedBarZeroSection21 F a b n x := by
  let i := nativeKellerMixedBarExteriorTotalUnitIndex21 a b n
  have e : (0 : ℤ)+(n+0)=n := by omega
  let i₀ := nativeKellerMixedBarExteriorTotalZeroIndex21 a b 0 n 0 e
  have hr : nativeKellerMixedBarExteriorTotalZeroProject21 F a b n
        (nativeKellerMixedBarExteriorTotalSection21 F a b n x) =
      nativeKellerMixedBarZeroPure21 F a b n i₀ (L.id a) x (M.id b) :=
    nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b a b 0 n 0 i.total e (L.id a) x (M.id b)
  have h (m : ℤ) (h₀ : n+0=m) (h₁ : 0+m=n) :
      nativeKellerMixedBarZeroPure21 F a b n ⟨a,b,0,n,0,m,h₀,h₁⟩ (L.id a) x (M.id b) =
        nativeKellerMixedBarZeroSection21 F a b n x := by
    have hm : m=n := (zero_add m).symm.trans h₁
    cases hm
    rfl
  exact hr.trans (h (n+0) rfl e)

theorem nativeKellerMixedBarExteriorTotalAugmentSection21 (n : ℤ) :
    (nativeKellerMixedBarExteriorTotalAugment21 F a b n).comp
      (nativeKellerMixedBarExteriorTotalSection21 F a b n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarExteriorTotalZeroProject21 F a b n
    (nativeKellerMixedBarExteriorTotalSection21 F a b n x)) = x
  rw [nativeKellerMixedBarExteriorTotalZeroProject_section21]
  exact nativeKellerMixedBarZeroAug_section21 F a b n x

#print axioms nativeKellerMixedBarExteriorTotalZeroProject_section21
#print axioms nativeKellerMixedBarExteriorTotalAugmentSection21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
