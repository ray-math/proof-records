import ProofLab.Erdos1011MaskFamilyEncode
import ProofLab.Erdos1011S8EqSemanticPremises

/- Translate the already-selected, relabelled tight package into extra premises
   of the stronger equality-system proof. No reselection of R or J. -/

theorem erdos1011_s8eq_selected_dom {P B : Finset (Finset (Fin 8))}
    (h : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K) :
    erdos1011S8EqPremise_hdom 0 (erdos1011EncodeFamily 8 B) (erdos1011EncodeFamily 8 P) := by
  intro m hm
  obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hm
  rw [erdos1011_weight16_eq_card_decode_8 _ (erdos1011_encode_lt 8 K),
    erdos1011_decode_encode,erdos1011_encodeFamily_cross]
  exact h K hK

theorem erdos1011_s8eq_selected_min {P B : Finset (Finset (Fin 8))} {R : Finset (Fin 8)}
    (h : ∀ I ∈ P, ∃ K ∈ B, K ⊆ R ∧ ¬Disjoint I K) :
    erdos1011S8EqPremise_hPmin (erdos1011Encode 8 R) (erdos1011EncodeFamily 8 B)
      (erdos1011EncodeFamily 8 P) := by
  intro m hm
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨K,hK,hsub,hmeet⟩ := h I hI
  refine ⟨erdos1011Encode 8 K,Finset.mem_image.mpr ⟨K,hK,rfl⟩,?_,?_⟩
  · apply (erdos1011_lp_mask_outside_iff (erdos1011_encode_lt 8 K) (erdos1011_encode_lt 8 R)).mpr
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  · intro hzero
    apply hmeet
    have hh := (erdos1011_and_eq_zero_iff_disjoint (erdos1011_encode_lt 8 I)
      (erdos1011_encode_lt 8 K)).mp hzero
    rwa [erdos1011_decode_encode,erdos1011_decode_encode] at hh

theorem erdos1011_s8eq_selected_covR {B : Finset (Finset (Fin 8))} {R : Finset (Fin 8)}
    (h : ∀ v ∈ R, ∃ K ∈ B, K ⊆ R ∧ v ∈ K) :
    erdos1011S8EqPremise_hBcovR (erdos1011Encode 8 R) (erdos1011EncodeFamily 8 B) := by
  intro v hv hbit
  let i : Fin 8 := ⟨v,hv⟩
  have hi : i ∈ R := by
    have hb := erdos1011_testBit_encode R i
    simpa [i,hbit] using hb.symm
  obtain ⟨K,hK,hsub,hKmem⟩ := h i hi
  refine ⟨erdos1011Encode 8 K,Finset.mem_image.mpr ⟨K,hK,rfl⟩,?_,?_⟩
  · apply (erdos1011_lp_mask_outside_iff (erdos1011_encode_lt 8 K) (erdos1011_encode_lt 8 R)).mpr
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  · have hb := erdos1011_testBit_encode K i
    simpa [i,hKmem] using hb

theorem erdos1011_s8eq_selected_nontight {P B : Finset (Finset (Fin 8))} {R : Finset (Fin 8)}
    (h : ∀ K ∈ B, ¬ K ⊆ R → K.card < Erdos1011.supportHits P K) :
    erdos1011S8EqPremise_hnonTight (erdos1011Encode 8 R) (erdos1011EncodeFamily 8 B)
      (erdos1011EncodeFamily 8 P) := by
  intro m hm hneq
  obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hm
  have hsub : ¬ K ⊆ R := by
    intro hs
    apply hneq
    apply (erdos1011_lp_mask_outside_iff (erdos1011_encode_lt 8 K) (erdos1011_encode_lt 8 R)).mpr
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  rw [erdos1011_weight16_eq_card_decode_8 _ (erdos1011_encode_lt 8 K),
    erdos1011_decode_encode,erdos1011_encodeFamily_cross]
  exact h K hK hsub

theorem erdos1011_encodeFamily_hitCount {s : Nat} (P : Finset (Finset (Fin s))) (v : Fin s) :
    ((erdos1011EncodeFamily s P).filter (fun I => I.testBit v.val = true)).card =
      Erdos1011.Packing.hitCount P (fun I j => decide (j ∈ I)) v := by
  classical
  unfold Erdos1011.Packing.hitCount erdos1011EncodeFamily
  have heq : (P.image (erdos1011Encode s)).filter (fun I => I.testBit v.val = true) =
      (P.filter (fun I => decide (v ∈ I))).image (erdos1011Encode s) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hmP,hmb⟩ := Finset.mem_filter.mp hm
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hmP
      apply Finset.mem_image.mpr
      refine ⟨I,Finset.mem_filter.mpr ⟨hI,?_⟩,rfl⟩
      rwa [erdos1011_testBit_encode] at hmb
    · intro hm
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hIP,hv⟩ := Finset.mem_filter.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨I,hIP,rfl⟩,?_⟩
      rwa [erdos1011_testBit_encode]
  rw [heq,Finset.card_image_of_injOn (fun I _ J _ hh => erdos1011_encode_injective s hh)]

theorem erdos1011_s8eq_selected_singcap {P : Finset (Finset (Fin 8))} {R J : Finset (Fin 8)}
    (h : ∀ v ∈ R, v ∉ J →
      Erdos1011.Packing.hitCount P (fun I j => decide (j ∈ I)) v ≤ J.card) :
    erdos1011S8EqPremise_hsingcap (erdos1011Encode 8 R) (erdos1011Encode 8 J)
      (erdos1011EncodeFamily 8 P) := by
  intro v hv hRv hJv
  let i : Fin 8 := ⟨v,hv⟩
  have hiR : i ∈ R := by
    have hb := erdos1011_testBit_encode R i
    simpa [i,hRv] using hb.symm
  have hiJ : i ∉ J := by
    intro hi
    apply hJv
    have hb := erdos1011_testBit_encode J i
    simpa [i,hi] using hb
  have hh := h i hiR hiJ
  have heq := erdos1011_encodeFamily_hitCount P i
  rw [erdos1011_weight16_eq_card_decode_8 _ (erdos1011_encode_lt 8 J),erdos1011_decode_encode]
  change (((erdos1011EncodeFamily 8 P).filter (fun I => I.testBit i.val = true)).card : Int) ≤ (J.card : Int)
  rw [heq]
  exact_mod_cast hh

theorem erdos1011_s8eq_selected_priceW {ell alpha : Nat} {E : Nat → Nat → Bool}
    {P : Finset (Finset (Fin 8))} {R J : Finset (Fin 8)}
    (hP : P ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 ell alpha E).toFinset)
    (hprice : ∀ U' : Finset (Finset (Fin 8)), P ⊆ U' →
      U' ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 ell alpha E).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b) :
    erdos1011S8EqPremise_hpriceW ell alpha (erdos1011Encode 8 R) (erdos1011Encode 8 J) E
      (erdos1011EncodeFamily 8 P) := by
  intro a ha b hb
  have hp := hprice _ hP le_rfl a b
  have hval := erdos1011_value_eq_row
    (u := erdos1011LPActualUniverse 8 ell alpha E)
    ((erdos1011_capUniverse_nodup 8 ell alpha).filter _)
    (fun I hI => by
      rw [erdos1011LPActualUniverse, List.mem_filter] at hI
      exact (erdos1011_mem_capUniverse hI.1).1)
    erdos1011_weight16_eq_card_decode_8 (erdos1011_encode_lt 8 R) (erdos1011_encode_lt 8 J) a b
  rw [erdos1011_decode_encode,erdos1011_decode_encode] at hval
  rw [hval,erdos1011_row_eq] at hp
  have hpint := Int.ofNat_le.mpr hp
  simp only [Nat.cast_mul,Nat.cast_add] at hpint
  rw [← erdos1011_sum_map_natCast_int,erdos1011LPActualUniverse,erdos1011_lp_actual_sum] at hpint
  rw [erdos1011_encodeFamily_weight P erdos1011_weight16_eq_card_decode_8,erdos1011_row_eq,Nat.cast_add]
  simp only [Nat.cast_mul,Nat.cast_add]
  have hsum : ∀ L : List Nat,
      (L.map (fun I => (erdos1011Residue (erdos1011Encode 8 R) (erdos1011Encode 8 J) a b I : Int) *
        (1 - erdos1011LPKilled 8 ell E I))).sum =
      (L.map (fun I => (erdos1011Residue (erdos1011Encode 8 R) (erdos1011Encode 8 J) a b I : Int))).sum -
      (L.map (fun I => (erdos1011Residue (erdos1011Encode 8 R) (erdos1011Encode 8 J) a b I : Int) *
        erdos1011LPKilled 8 ell E I)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons I L ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [hsum,erdos1011_sum_map_natCast_int] at hpint
  omega

#print axioms erdos1011_s8eq_selected_dom
#print axioms erdos1011_s8eq_selected_min
#print axioms erdos1011_s8eq_selected_covR
#print axioms erdos1011_s8eq_selected_nontight
#print axioms erdos1011_encodeFamily_hitCount
#print axioms erdos1011_s8eq_selected_singcap
#print axioms erdos1011_s8eq_selected_priceW
