import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2

/-! Actual two-step roster for the square on one original total-cell
inclusion. Both lists retain their occurrences, order and target
indices. This is the genuine expansion of D_(n+1) D_n, not a
separately defined differential or a square-zero assertion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalD2_list_eval21 {X V Y : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    (ls : List X) (f : X → V →ₗ[k] Y) (x : V) :
    ((ls.map f).sum) x=(ls.map (fun j => f j x)).sum := by
  induction ls with
  | nil => rfl
  | cons j ls ih =>
    simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,ih]

theorem nativeKellerMixedBarExteriorTotalD2_put_roster21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map
        (fun f => ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map
          (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum)).sum := by
  let d₂ := nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
  let read := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b f
  let term := fun f : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map
      (fun g => nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x))).sum
  have hread (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) : d₂ (read f x)=term f :=
    (nativeKellerMixedBarExteriorTotalD_put21 F a b (n+1) f.target (f.linear x)).trans
      (totalD2_list_eval21 (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target)
        (nativeKellerMixedBarExteriorTotalFaceRead21 F a b) (f.linear x))
  have hs (ls : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i)) :
      d₂ ((ls.map read).sum x)=(ls.map term).sum := by
    induction ls with
    | nil =>
      simp only [List.map_nil,List.sum_nil,LinearMap.zero_apply,map_zero]
    | cons f ls ih =>
      simp only [List.map_cons,List.sum_cons,LinearMap.add_apply,map_add,hread,ih]
  exact (congrArg d₂ (nativeKellerMixedBarExteriorTotalD_put21 F a b n i x)).trans
    (hs (nativeKellerMixedBarExteriorTotalFaces21 F a b n i))

#print axioms nativeKellerMixedBarExteriorTotalD2_put_roster21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
