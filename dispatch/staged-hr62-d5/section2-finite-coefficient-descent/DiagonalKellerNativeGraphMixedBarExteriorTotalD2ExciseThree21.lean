import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2Roster21

/-! Remove one actual second occurrence in each of three consecutive
first occurrences of the original D² roster. The unaffected list
is ordered as before; no equality test on face values is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem totalD2Excise_flatMapSum21 {X Y : Type*} [AddCommMonoid Y]
    (row : X → List Y) (xs : List X) :
    (xs.flatMap row).sum=(xs.map (fun f => (row f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons f fs ih => rw [List.flatMap_cons,List.map_cons,List.sum_append,List.sum_cons,ih]

theorem nativeKellerMixedBarExteriorTotalD2_put_exciseThree21
    (n : ℤ) (i : NativeKellerMixedBarExteriorIndex21 S T n)
    (x : NativeKellerMixedBarGradedExteriorCell21 F a b n i)
    (f₀ f₁ f₂ : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
    (g₀ : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₀.target)
    (g₁ : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₁.target)
    (g₂ : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₂.target)
    (pre post : List (NativeKellerMixedBarExteriorTotalFace21 F a b n i))
    (pre₀ post₀ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₀.target))
    (pre₁ post₁ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₁.target))
    (pre₂ post₂ : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f₂.target))
    (hs : nativeKellerMixedBarExteriorTotalFaces21 F a b n i=pre++(f₀::f₁::f₂::post))
    (h₀ : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₀.target=pre₀++(g₀::post₀))
    (h₁ : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₁.target=pre₁++(g₁::post₁))
    (h₂ : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f₂.target=pre₂++(g₂::post₂)) :
    let term (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
        (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) :=
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
    let row (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
      (nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (term f)
    let rest := pre.flatMap row ++ (pre₀++post₀).map (term f₀) ++
      (pre₁++post₁).map (term f₁) ++ (pre₂++post₂).map (term f₂) ++ post.flatMap row
    nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
        (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      rest.sum+(term f₀ g₀+term f₁ g₁+term f₂ g₂) := by
  intro term row rest
  have hOne (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
      (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target)
      (ps ts : List (NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target))
      (h : nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target=ps++(g::ts)) :
      (row f).sum=((ps++ts).map (term f)).sum+term f g := by
    change ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (term f)).sum=_
    simp only [h,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    ac_rfl
  have hRows : ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map
      (fun f => (row f).sum)).sum =
      (pre.flatMap row).sum+((row f₀).sum+((row f₁).sum+((row f₂).sum+(post.flatMap row).sum))) := by
    simp only [hs,List.map_append,List.map_cons,List.sum_append,List.sum_cons,totalD2Excise_flatMapSum21]
  have hFull : nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
      (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
      ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map (fun f => (row f).sum)).sum :=
    nativeKellerMixedBarExteriorTotalD2_put_roster21 F a b n i x
  calc
    _ = _ := hFull.trans hRows
    _ = _ := by
      change _ = (pre.flatMap row ++ (pre₀++post₀).map (term f₀) ++
        (pre₁++post₁).map (term f₁) ++ (pre₂++post₂).map (term f₂) ++ post.flatMap row).sum+
        (term f₀ g₀+term f₁ g₁+term f₂ g₂)
      rw [hOne f₀ g₀ pre₀ post₀ h₀,hOne f₁ g₁ pre₁ post₁ h₁,hOne f₂ g₂ pre₂ post₂ h₂]
      simp only [List.sum_append]
      ac_rfl

#print axioms nativeKellerMixedBarExteriorTotalD2_put_exciseThree21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
