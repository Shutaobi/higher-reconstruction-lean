import HigherReconstruction.DiagonalKellerNativeHochBarSidePairSites21

/-! Place an existing native pair occurrence under the literal
preceding shape, including a pair that was already a tail occurrence.
For a nonempty suffix the original ordered site list has exactly
one prefix entry per preceding letter before the placed suffix list. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe w
variable {S : Type w}

def nativeKellerSidePairUnderPrefix21 {x a y : S} (v : NativeHochShape31 S a y)
    {s : NativeHochShape31 S x a} (J : NativeKellerSidePairSite21 s) :
    NativeKellerSidePairSite21 (nativeHochShapeAppend31 v s) :=
  NativeHochShape31.rec (motive:=fun _ u => NativeKellerSidePairSite21 (nativeHochShapeAppend31 u s))
    J (fun {_ z} p _ ih => NativeKellerSidePairSite21.tail (z:=z) p ih) v

theorem nativeKellerSidePairUnderPrefix_head21 {x a₀ a₁ a₂ y : S}
    (v : NativeHochShape31 S a₂ y) (s : NativeHochShape31 S x a₀) (p q : ℤ) :
    nativeKellerSidePairUnderPrefix21 v (NativeKellerSidePairSite21.head (a₁:=a₁) (a₂:=a₂) s p q)=
      nativeKellerSidePairAfter21 (a₁:=a₁) v s p q := by
  induction v with
  | nil => rfl
  | @cons y z g v ih => exact congrArg (NativeKellerSidePairSite21.tail (z:=z) g) ih

private theorem underPrefix_appendPos21 {x a y : S} (v : NativeHochShape31 S a y)
    (s : NativeHochShape31 S x a) (h : 0<nativeHochLength31 s) :
    0<nativeHochLength31 (nativeHochShapeAppend31 v s) := by
  cases v with
  | nil => exact h
  | cons g v => exact Nat.succ_pos _

private theorem underPrefix_consSites21 {x y z : S} (s : NativeHochShape31 S x y) (p : ℤ)
    (h : 0<nativeHochLength31 s) :
    ∃ lead : NativeKellerSidePairSite21 (.cons (z:=z) p s),
      nativeKellerSidePairSites21 (.cons (z:=z) p s)=
        lead::(nativeKellerSidePairSites21 s).map (NativeKellerSidePairSite21.tail (z:=z) p) := by
  cases s with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons q tail => exact ⟨NativeKellerSidePairSite21.head (a₂:=z) tail p q,rfl⟩

theorem nativeKellerSidePairSites_underPrefix_order21 {x a y : S} (v : NativeHochShape31 S a y)
    (s : NativeHochShape31 S x a) (h : 0<nativeHochLength31 s) :
    ∃ pre : List (NativeKellerSidePairSite21 (nativeHochShapeAppend31 v s)),
      pre.length=nativeHochLength31 v ∧
      nativeKellerSidePairSites21 (nativeHochShapeAppend31 v s)=
        pre++(nativeKellerSidePairSites21 s).map (nativeKellerSidePairUnderPrefix21 v) := by
  induction v with
  | nil =>
    refine ⟨[],rfl,?_⟩
    change nativeKellerSidePairSites21 s=(nativeKellerSidePairSites21 s).map _root_.id
    exact (List.map_id (nativeKellerSidePairSites21 s)).symm
  | @cons y z p v ih =>
    let W := nativeHochShapeAppend31 v s
    let lift : NativeKellerSidePairSite21 W → NativeKellerSidePairSite21 (.cons (z:=z) p W) :=
      NativeKellerSidePairSite21.tail (z:=z) p
    obtain ⟨pre,hpre,ht⟩ := ih
    obtain ⟨lead,hl⟩ := underPrefix_consSites21 (z:=z) W p (underPrefix_appendPos21 v s h)
    refine ⟨lead::pre.map lift,?_,?_⟩
    · change (lead::pre.map lift).length=nativeHochLength31 v+1
      rw [List.length_cons,List.length_map,hpre]
    · let placed : NativeKellerSidePairSite21 s → NativeKellerSidePairSite21 (.cons (z:=z) p W) :=
        nativeKellerSidePairUnderPrefix21 (.cons (z:=z) p v)
      have hMap : (nativeKellerSidePairSites21 W).map lift =
          pre.map lift++(nativeKellerSidePairSites21 s).map placed := by
        simpa only [List.map_append,List.map_map] using congrArg (List.map lift) ht
      change nativeKellerSidePairSites21 (.cons (z:=z) p W) =
        (lead::pre.map lift)++(nativeKellerSidePairSites21 s).map placed
      calc
        _ = lead::(nativeKellerSidePairSites21 W).map lift := hl
        _ = lead::(pre.map lift++(nativeKellerSidePairSites21 s).map placed) := congrArg (List.cons lead) hMap
        _ = _ := List.cons_append.symm

#print axioms nativeKellerSidePairUnderPrefix21
#print axioms nativeKellerSidePairUnderPrefix_head21
#print axioms nativeKellerSidePairSites_underPrefix_order21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
