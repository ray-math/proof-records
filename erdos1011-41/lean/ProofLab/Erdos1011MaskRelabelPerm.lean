import ProofLab.Erdos1011RowRelabelTransport

/-- A relabeling followed by its inverse recovers every bounded mask. -/
theorem erdos1011_relabel_inverse {s m : Nat}
    (π : Equiv.Perm (Fin s)) (hm : m < 2 ^ s) :
    erdos1011RelabelMask s π.symm (erdos1011RelabelMask s π m) = m := by
  apply erdos1011_decode_inj (erdos1011_relabel_lt π.symm _) hm
  rw [erdos1011_relabel_decode, erdos1011_relabel_decode]
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, h⟩ := Finset.mem_map.mp hv
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp hw
    change π.symm w = v at h
    change π u = w at he
    rw [← he, Equiv.symm_apply_apply] at h
    simpa [h] using hu
  · intro hv
    apply Finset.mem_map.mpr
    refine ⟨π v, Finset.mem_map.mpr ⟨v,hv,rfl⟩, ?_⟩
    exact π.symm_apply_apply v

/-- Membership of a relabeled mask at the relabeled vertex. -/
theorem erdos1011_relabel_testBit {s m : Nat}
    (π : Equiv.Perm (Fin s)) (v : Fin s) :
    (erdos1011RelabelMask s π m).testBit (π v).val = m.testBit v.val := by
  apply Bool.eq_iff_iff.mpr
  rw [← erdos1011_mem_decode (v := π v), erdos1011_relabel_decode,
      ← erdos1011_mem_decode (v := v)]
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_map.mp h
    change π u = π v at he
    simpa [π.injective he] using hu
  · intro h
    exact Finset.mem_map.mpr ⟨v,h,rfl⟩

/-- A bounded duplicate-free universe closed in both directions is permuted
    by the mask relabeling. -/
theorem erdos1011_relabel_universe_perm {s : Nat}
    (π : Equiv.Perm (Fin s)) (U : List Nat)
    (hn : U.Nodup) (hb : ∀ i ∈ U, i < 2 ^ s)
    (hf : ∀ i ∈ U, erdos1011RelabelMask s π i ∈ U)
    (hr : ∀ i ∈ U, erdos1011RelabelMask s π.symm i ∈ U) :
    (U.map (erdos1011RelabelMask s π)).Perm U := by
  have hm : (U.map (erdos1011RelabelMask s π)).Nodup :=
    hn.map_on (fun i hi j hj hij => erdos1011_relabel_inj π (hb i hi) (hb j hj) hij)
  apply (List.perm_ext_iff_of_nodup hm hn).2
  intro i
  rw [List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact hf j hj
  · intro hi
    refine ⟨erdos1011RelabelMask s π.symm i, hr i hi, ?_⟩
    exact erdos1011_relabel_inverse π.symm (hb i hi)

#print axioms erdos1011_relabel_inverse
#print axioms erdos1011_relabel_testBit
#print axioms erdos1011_relabel_universe_perm
