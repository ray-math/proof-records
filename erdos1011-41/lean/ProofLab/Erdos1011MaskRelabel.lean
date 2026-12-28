import ProofLab.Erdos1011PriceBridge

/- General support-mask reindexing under a vertex permutation.
   Draft for the n=42 allowance path, to be checked by Lean.
   This is not yet the graph/family transport theorem: cycle adjacency,
   candidate orientation, coverage/rainbow, and representative completeness
   must be connected separately. -/

noncomputable def erdos1011RelabelMask (s : Nat)
    (π : Equiv.Perm (Fin s)) (m : Nat) : Nat :=
  erdos1011Encode s ((erdos1011Decode s m).map π.toEmbedding)

theorem erdos1011_relabel_lt {s : Nat} (π : Equiv.Perm (Fin s)) (m : Nat) :
    erdos1011RelabelMask s π m < 2 ^ s :=
  erdos1011_encode_lt s _

theorem erdos1011_relabel_decode {s : Nat}
    (π : Equiv.Perm (Fin s)) (m : Nat) :
    erdos1011Decode s (erdos1011RelabelMask s π m) =
      (erdos1011Decode s m).map π.toEmbedding :=
  erdos1011_decode_encode _

theorem erdos1011_relabel_inj {s i j : Nat}
    (π : Equiv.Perm (Fin s)) (hi : i < 2 ^ s) (hj : j < 2 ^ s)
    (h : erdos1011RelabelMask s π i = erdos1011RelabelMask s π j) :
    i = j := by
  apply erdos1011_decode_inj hi hj
  apply Finset.map_injective π.toEmbedding
  rw [← erdos1011_relabel_decode, ← erdos1011_relabel_decode, h]

theorem erdos1011_relabel_subset {s i j : Nat}
    (π : Equiv.Perm (Fin s)) (hi : i < 2 ^ s) (hj : j < 2 ^ s) :
    erdos1011RelabelMask s π i &&& erdos1011RelabelMask s π j =
      erdos1011RelabelMask s π i ↔ i &&& j = i := by
  rw [← erdos1011_decode_subset_iff
    (erdos1011_relabel_lt π i) (erdos1011_relabel_lt π j),
    erdos1011_relabel_decode, erdos1011_relabel_decode,
    Finset.map_subset_map, erdos1011_decode_subset_iff hi hj]

theorem erdos1011_relabel_and {s : Nat}
    (π : Equiv.Perm (Fin s)) (i j : Nat) :
    erdos1011RelabelMask s π (i &&& j) =
      erdos1011RelabelMask s π i &&& erdos1011RelabelMask s π j := by
  apply erdos1011_decode_inj (erdos1011_relabel_lt π _)
    (Nat.and_lt_two_pow _ (erdos1011_relabel_lt π j))
  simp only [erdos1011_relabel_decode, erdos1011_decode_and,
    Finset.map_inter]

theorem erdos1011_relabel_outside {s : Nat}
    (π : Equiv.Perm (Fin s)) (r j : Nat) :
    erdos1011RelabelMask s π (erdos1011Outside r j) =
      erdos1011Outside (erdos1011RelabelMask s π r)
        (erdos1011RelabelMask s π j) := by
  apply erdos1011_decode_inj (erdos1011_relabel_lt π _)
    (erdos1011_outside_lt (erdos1011_relabel_lt π _) (erdos1011_relabel_lt π _))
  simp only [erdos1011_relabel_decode, erdos1011_decode_outside,
    Finset.map_sdiff]

theorem erdos1011_relabel_weight {s : Nat}
    (π : Equiv.Perm (Fin s)) {m : Nat} (hm : m < 2 ^ s)
    (hw : ∀ k, k < 2 ^ s →
      erdos1011Weight16 k = (erdos1011Decode s k).card) :
    erdos1011Weight16 (erdos1011RelabelMask s π m) =
      erdos1011Weight16 m := by
  rw [hw _ (erdos1011_relabel_lt π m), hw _ hm,
    erdos1011_relabel_decode, Finset.card_map]

theorem erdos1011_relabel_zero {s : Nat}
    (π : Equiv.Perm (Fin s)) :
    erdos1011RelabelMask s π 0 = 0 := by
  have h0 : erdos1011Decode s 0 = ∅ := by
    ext v
    simp [erdos1011_mem_decode]
  apply erdos1011_decode_inj (erdos1011_relabel_lt π 0)
  · exact Nat.two_pow_pos s
  · rw [erdos1011_relabel_decode, h0, Finset.map_empty]

theorem erdos1011_relabel_meet_zero {s i j : Nat}
    (π : Equiv.Perm (Fin s)) (hj : j < 2 ^ s) :
    erdos1011RelabelMask s π i &&& erdos1011RelabelMask s π j = 0 ↔
      i &&& j = 0 := by
  rw [← erdos1011_relabel_and]
  constructor
  · intro h
    apply erdos1011_relabel_inj π (Nat.and_lt_two_pow _ hj)
      (Nat.two_pow_pos s)
    rwa [erdos1011_relabel_zero]
  · intro h
    rw [h, erdos1011_relabel_zero]

/-- The arithmetic row term is invariant under the same relabeling. -/
theorem erdos1011_relabel_residue {s i r j : Nat}
    (π : Equiv.Perm (Fin s)) (a b : Nat)
    (hi : i < 2 ^ s) (hr : r < 2 ^ s) (hj : j < 2 ^ s)
    (hw : ∀ k, k < 2 ^ s →
      erdos1011Weight16 k = (erdos1011Decode s k).card) :
    erdos1011Residue (erdos1011RelabelMask s π r)
      (erdos1011RelabelMask s π j) a b (erdos1011RelabelMask s π i) =
      erdos1011Residue r j a b i := by
  unfold erdos1011Residue
  simp only [erdos1011_relabel_meet_zero π hr,
    erdos1011_relabel_meet_zero π hj]
  rw [erdos1011_relabel_weight π hi hw,
    ← erdos1011_relabel_outside, ← erdos1011_relabel_and,
    erdos1011_relabel_weight π
      (Nat.and_lt_two_pow i (erdos1011_outside_lt hr hj)) hw]

/-- Invariance of a row over the relabeled universe list, before the
    separate permutation-invariance theorem identifying that list with U. -/
theorem erdos1011_relabel_row_map {s r j : Nat}
    (π : Equiv.Perm (Fin s)) (U : List Nat) (a b : Nat)
    (hr : r < 2 ^ s) (hj : j < 2 ^ s)
    (hU : ∀ i ∈ U, i < 2 ^ s)
    (hw : ∀ k, k < 2 ^ s →
      erdos1011Weight16 k = (erdos1011Decode s k).card) :
    erdos1011Row (U.map (erdos1011RelabelMask s π))
      (erdos1011RelabelMask s π r)
      (erdos1011RelabelMask s π j) a b =
      erdos1011Row U r j a b := by
  have hfold : ∀ acc : Nat,
      (U.map (erdos1011RelabelMask s π)).foldl
        (fun acc i => acc + erdos1011Residue (erdos1011RelabelMask s π r)
          (erdos1011RelabelMask s π j) a b i) acc =
      U.foldl (fun acc i => acc + erdos1011Residue r j a b i) acc := by
    intro acc
    induction U generalizing acc with
    | nil => rfl
    | cons i U ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [erdos1011_relabel_residue π a b (hU i (by simp)) hr hj hw]
      exact ih (fun k hk => hU k (List.mem_cons_of_mem i hk)) _
  unfold erdos1011Row
  rw [hfold, erdos1011_relabel_weight π hj hw,
    ← erdos1011_relabel_outside,
    erdos1011_relabel_weight π (erdos1011_outside_lt hr hj) hw]

#print axioms erdos1011_relabel_and
#print axioms erdos1011_relabel_outside
#print axioms erdos1011_relabel_weight
#print axioms erdos1011_relabel_meet_zero
#print axioms erdos1011_relabel_residue
#print axioms erdos1011_relabel_row_map
