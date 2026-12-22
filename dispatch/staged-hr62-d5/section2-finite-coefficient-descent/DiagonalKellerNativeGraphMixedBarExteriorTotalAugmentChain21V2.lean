import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugmentNilChain21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugmentOneChain21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The augmentation equation for the original ordinary exterior total,
in every degree. The only small-arity cases are the original
nil/nil, one-A and one-B cells; high arity was treated directly on
the entire cell. No differential square or homotopy is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarExteriorTotalAugmentD_comp21 (n : ℤ) :
    (nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)).comp
      (nativeKellerMixedBarExteriorTotalD21 F a b n) =
    ((M.hom b (F.obj a)).d n).comp (nativeKellerMixedBarExteriorTotalAugment21 F a b n) := by
  apply DirectSum.linearMap_ext
  intro i
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o aT x bT y z
  change nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i z)) =
    (M.hom b (F.obj a)).d n
      (nativeKellerMixedBarExteriorTotalAugment21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i z))
  by_cases hi : 1 < nativeKellerMixedBarInteriorArity21 i.inner
  · exact nativeKellerMixedBarExteriorTotalAugmentD_high_put21 F a b n i hi z
  · rcases i with ⟨b₀,a₁,⟨c,d,uA,m,uB⟩,j,r,e⟩
    cases uA with
    | nil =>
      cases uB with
      | nil =>
        have hn : j+(m+r)=n := by
          have h := e
          change j+((0+(m+0))+0+r)=n at h
          omega
        cases aT
        cases bT
        exact nativeKellerMixedBarExteriorTotalAugmentD_nil_pure21 F a b _ _ j m r hn o x y
      | cons p v =>
        cases v with
        | nil =>
          cases aT
          rcases bT with ⟨g,β⟩
          cases β
          exact nativeKellerMixedBarExteriorTotalAugmentD_rightOne_pure21 F a b _ _ _ j m p r e o x g y
        | cons _ v =>
          exfalso
          apply hi
          change (1 : ℕ) < 0+(nativeHochLength31 v+1+1)
          omega
    | cons p v =>
      cases uB with
      | nil =>
        cases v with
        | nil =>
          rcases aT with ⟨g,α⟩
          cases α
          cases bT
          exact nativeKellerMixedBarExteriorTotalAugmentD_leftOne_pure21 F a b _ _ _ j p m r e o g x y
        | cons _ v =>
          exfalso
          apply hi
          change (1 : ℕ) < (nativeHochLength31 v+1+1)+0
          omega
      | cons _ w =>
        exfalso
        apply hi
        change (1 : ℕ) < (nativeHochLength31 v+1)+(nativeHochLength31 w+1)
        omega

#print axioms nativeKellerMixedBarExteriorTotalAugmentD_comp21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
