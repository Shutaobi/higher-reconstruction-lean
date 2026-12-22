import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2ExteriorCrossSectors21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalOutsideD2Cross21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalOutsideD2Diagonal21

/-! The complete exterior–exterior part of the actual D² selector.
Both unary squares and every opposite-end pair cancel here.
The two same-end unary/product pairs and the two same-end product
squares are retained, rather than incorrectly claimed to be zero
without the corresponding interior unary and merge faces. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalD2SameEndResidual21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n) (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    NativeKellerMixedBarExteriorTotal21 F a b ((n+1)+1) :=
  let v := nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x
  (v .leftUnary .leftProduct+v .leftProduct .leftUnary+v .leftProduct .leftProduct)+
    (v .rightUnary .rightProduct+v .rightProduct .rightUnary+v .rightProduct .rightProduct)

private theorem totalD2Exterior_scalarResidual21 {V : Type*} [AddCommMonoid V]
    (f : NativeKellerMixedBarExteriorD2Sector21 → NativeKellerMixedBarExteriorD2Sector21 → V)
    (hL : f .leftUnary .leftUnary=0)
    (hR : f .rightUnary .rightUnary=0)
    (hD : f .leftUnary .rightUnary+f .rightUnary .leftUnary=0)
    (hRP : f .rightProduct .leftUnary+f .leftUnary .rightProduct=0)
    (hLP : f .rightUnary .leftProduct+f .leftProduct .rightUnary=0)
    (hPP : f .leftProduct .rightProduct+f .rightProduct .leftProduct=0) :
    (nativeKellerMixedBarExteriorD2OutsideOrder21.map (fun s =>
      (nativeKellerMixedBarExteriorD2OutsideOrder21.map (f s)).sum)).sum =
      (f .leftUnary .leftProduct+f .leftProduct .leftUnary+f .leftProduct .leftProduct)+
      (f .rightUnary .rightProduct+f .rightProduct .rightUnary+f .rightProduct .rightProduct) := by
  letI : Std.Associative (fun x y : V => x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : V => x+y) := ⟨add_comm⟩
  simp only [nativeKellerMixedBarExteriorD2OutsideOrder21,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  calc
    _ = (f .leftUnary .leftUnary+f .rightUnary .rightUnary)+
        (f .leftUnary .rightUnary+f .rightUnary .leftUnary)+
        (f .rightProduct .leftUnary+f .leftUnary .rightProduct)+
        (f .rightUnary .leftProduct+f .leftProduct .rightUnary)+
        (f .leftProduct .rightProduct+f .rightProduct .leftProduct)+
        ((f .leftUnary .leftProduct+f .leftProduct .leftUnary+f .leftProduct .leftProduct)+
        (f .rightUnary .rightProduct+f .rightProduct .rightUnary+f .rightProduct .rightProduct)) := by ac_rfl
    _ = _ := by simp only [hL,hR,hD,hRP,hLP,hPP,zero_add]

private theorem totalD2Exterior_trimValue21 {V : Type*} [AddMonoid V] (x : V) : (x+0)+0=x :=
  (add_zero (x+0)).trans (add_zero x)

theorem nativeKellerMixedBarExteriorTotalD2Outside_eq_sameEndResidual21 (n : ℤ)
    (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i) :
    nativeKellerMixedBarExteriorTotalD2OutsideValue21 F a b n i x =
      nativeKellerMixedBarExteriorTotalD2SameEndResidual21 F a b n i x := by
  let v := nativeKellerMixedBarExteriorTotalD2SectorValue21 F a b n i x
  let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
  let fLL := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fL.target
  let fRR := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) fR.target
  let fLR := nativeKellerMixedBarExteriorTotalRightD21 F a b (n+1) fL.target
  let fRL := nativeKellerMixedBarExteriorTotalLeftD21 F a b (n+1) fR.target
  have hL : v .leftUnary .leftUnary=0 := by
    let y := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLL (fL.linear x)
    change (y+0)+0=0
    exact (totalD2Exterior_trimValue21 y).trans
      (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalLeftOutsideD_square21 F a b n i) x)
  have hR : v .rightUnary .rightUnary=0 := by
    let y := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRR (fR.linear x)
    change (y+0)+0=0
    exact (totalD2Exterior_trimValue21 y).trans
      (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalRightOutsideD_square21 F a b n i) x)
  have hD : v .leftUnary .rightUnary+v .rightUnary .leftUnary=0 := by
    let y := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fLR (fL.linear x)
    let z := nativeKellerMixedBarExteriorTotalFaceRead21 F a b fRL (fR.linear x)
    change ((y+0)+0)+((z+0)+0)=0
    exact (congrArg₂ (fun y z => y+z) (totalD2Exterior_trimValue21 y) (totalD2Exterior_trimValue21 z)).trans
      (LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalOutsideD_cross21 F a b n i) x)
  exact totalD2Exterior_scalarResidual21 v hL hR hD
    (nativeKellerMixedBarExteriorTotalD2RightProductLeftUnary_zero21 F a b n i x)
    (nativeKellerMixedBarExteriorTotalD2RightUnaryLeftProduct_zero21 F a b n i x)
    (nativeKellerMixedBarExteriorTotalD2OppositeProducts_zero21 F a b n i x)

#print axioms nativeKellerMixedBarExteriorTotalD2Outside_eq_sameEndResidual21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
