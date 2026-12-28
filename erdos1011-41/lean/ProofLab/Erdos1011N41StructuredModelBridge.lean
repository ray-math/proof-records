import ProofLab.Erdos1011N41StructuredEncodeTight
import ProofLab.Erdos1011StructuredGeneral

namespace ProofLab.Erdos1011N41

theorem structured_encode_family_mem {s : Nat} {A : Finset (Finset (Fin s))} {U : List Nat}
    (hu : ∀ m ∈ U, m < 2^s)
    (hA : A ⊆ erdos1011DecodeFamily s U.toFinset) :
    ∀ m ∈ erdos1011EncodeFamily s A, m ∈ U := by
  intro m hm
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (hA hI)
  rw [← he, erdos1011_encode_decode (hu i (List.mem_toFinset.mp hi))]
  exact List.mem_toFinset.mp hi

theorem structured_weight_bound_row {s : Nat} {U : List Nat}
    {P : Finset (Finset (Fin s))} {R J : Finset (Fin s)} {a b q : Nat}
    (hnodup : U.Nodup) (hu : ∀ m ∈ U, m < 2^s)
    (hw : ∀ m, m < 2^s → erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hprice : 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value
      (erdos1011DecodeFamily s U.toFinset) R J a b)
    (hrow : erdos1011Row U (erdos1011Encode s R) (erdos1011Encode s J) a b ≤ 2*q) :
    erdos1011Weight (erdos1011EncodeFamily s P) ≤ (q : Int) := by
  have he := erdos1011_value_eq_row hnodup hu hw (erdos1011_encode_lt s R) (erdos1011_encode_lt s J) a b
  rw [erdos1011_decode_encode,erdos1011_decode_encode] at he
  rw [he] at hprice
  rw [erdos1011_encodeFamily_weight P hw]
  omega

def structuredColour {s : Nat} (col : List Nat)
    (hval : ∀ v < s, col[v]! < 3) (i : Fin s) : Fin 3 := ⟨col[i.val]!,hval i.val i.isLt⟩

theorem structured_rainbow_mask {s : Nat} {col : List Nat} {I : Finset (Fin s)}
    (hval : ∀ v < s, col[v]! < 3) (hr : Erdos1011Rainbow (structuredColour col hval) I) :
    erdos1011IsRainbow s (erdos1011Encode s I) col = true := by
  have h : ∀ d : Nat, d < 3 → (List.range s).any (fun v => (erdos1011Encode s I).testBit v && col[v]! == d) = true := by
    intro d hd
    obtain ⟨v,hv,hc⟩ := hr ⟨d,hd⟩
    apply List.any_eq_true.mpr
    refine ⟨v.val,List.mem_range.mpr v.isLt,?_⟩
    have hb := erdos1011_testBit_encode I v
    have hc' : col[v.val]! = d := congrArg Fin.val hc
    simp [hb,hv,hc']
  unfold erdos1011IsRainbow
  dsimp only

  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]
  rfl

theorem structured_rainbow_family {s : Nat} {K : SimpleGraph (Fin s)}
    {edges : List (Nat × Nat)} {U fams : List Nat} {W : List (Nat × List Nat)}
    {A : Finset (Finset (Fin s))}
    (hA : ∀ m ∈ erdos1011EncodeFamily s A, m ∈ U)
    (hcover : ∀ i j : Fin s, K.Adj i j → (i.val,j.val) ∈ edges ∨ (j.val,i.val) ∈ edges)
    (hrich : ∀ c : Fin s → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hW : W.map Prod.fst = fams)
    (hcol : ∀ p ∈ W, ∀ v < s, p.2[v]! < 3)
    (hproper : ∀ p ∈ W, edges.all (fun e => p.2[e.1]! != p.2[e.2]!) = true)
    (hbit : ∀ p ∈ W, ∀ j (hj : j < U.length), erdos1011IsRainbow s U[j] p.2 = true → p.1.testBit j = true) :
    ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ erdos1011EncodeFamily s A := by
  intro fam hf
  rw [← hW] at hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  have hc : ∀ i j : Fin s, K.Adj i j → structuredColour p.2 (hcol p hp) i ≠ structuredColour p.2 (hcol p hp) j := by
    intro i j hij he
    have he' : p.2[i.val]! = p.2[j.val]! := congrArg Fin.val he
    rcases hcover i j hij with h | h
    · have h' := List.all_eq_true.mp (hproper p hp) _ h
      simp [he'] at h'
    · have h' := List.all_eq_true.mp (hproper p hp) _ h
      simp [he'] at h'
  obtain ⟨I,hI,hR⟩ := hrich _ hc
  have hmem : erdos1011Encode s I ∈ erdos1011EncodeFamily s A := Finset.mem_image.mpr ⟨I,hI,rfl⟩
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp (hA _ hmem)
  have hr := structured_rainbow_mask (hcol p hp) hR
  refine ⟨j,hj,hbit p hp j hj (by rw [hget]; exact hr),?_⟩
  rwa [getElem!_pos U j hj,hget]

#print axioms structured_encode_family_mem
#print axioms structured_weight_bound_row
#print axioms structured_rainbow_mask
#print axioms structured_rainbow_family
end ProofLab.Erdos1011N41
