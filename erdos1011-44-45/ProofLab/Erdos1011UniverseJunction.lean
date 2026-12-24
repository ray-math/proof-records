import ProofLab.Erdos1011ModelJunction
import ProofLab.Erdos1011AssignmentJunction
import ProofLab.Erdos1011Pricing10Junction
import ProofLab.Erdos1011BinomialRefined
import ProofLab.Erdos1011U8L7Complete
import ProofLab.Erdos1011U8L5Complete
import ProofLab.Erdos1011U9L7Complete
import ProofLab.Erdos1011U9L5Complete
import ProofLab.Erdos1011U9L9Complete
import ProofLab.Erdos1011U10L7Complete
import ProofLab.Erdos1011U10L9Complete
import ProofLab.Erdos1011U10L5Complete
import ProofLab.Erdos1011U9L5ExtComplete
import ProofLab.Erdos1011U10L5ExtComplete
import ProofLab.Erdos1011U9L7ExtComplete
import ProofLab.Erdos1011U10L7ExtComplete
import ProofLab.Erdos1011U10L5Ext3Complete
import ProofLab.Erdos1011U10L5Ext4Complete
import ProofLab.Erdos1011U10L5Ext6Complete
import ProofLab.Erdos1011U8L5Q32Complete
import ProofLab.Erdos1011U8L5Q31AComplete
import ProofLab.Erdos1011U8L5Q31BComplete

/- Erdős #1011, universe 인증서 접합 (2026-12-20).

생성된 universe 데이터를 라벨링된 잔여 그래프의
surplus bound로 연결한다. 공통 논법: A,B는 Cℓ+추가 간선 E를
포함하는 K의 독립집합족이라 decode(FilterEdges U0 E) 안에 있고,
coverage와 hit 검사로 refined 가격 bound가 surplus≤q를 준다.
-/

open SimpleGraph

/-- 라벨링된 사이클 간선 목록. -/
def erdos1011CycleEdges (ell : Nat) : List (Nat × Nat) :=
  (List.range ell).map fun i => (i, (i + 1) % ell)

theorem erdos1011_cycle_adj_of_mem {s ell : Nat} (hell : 2 ≤ ell)
    (hells : ell ≤ s) {K : SimpleGraph (Fin s)}
    (hcyc : Erdos1011.cycleGraph s ell ≤ K) :
    ∀ p ∈ erdos1011CycleEdges ell, ∀ (h1 : p.1 < s) (h2 : p.2 < s),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ := by
  intro p hp h1 h2
  unfold erdos1011CycleEdges at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hiell : i < ell := List.mem_range.mp hi
  apply hcyc
  show (Erdos1011.cycleGraph s ell).Adj ⟨i, h1⟩ ⟨(i + 1) % ell, h2⟩
  unfold Erdos1011.cycleGraph Erdos1011.cycleRel
  simp only [SimpleGraph.fromRel, ne_eq, Fin.mk.injEq]
  refine ⟨?_, Or.inl ⟨hiell, Nat.mod_lt _ (by omega), Or.inl trivial⟩⟩
  intro h
  have : (i + 1) % ell = i := h.symm
  rcases Nat.lt_or_ge (i + 1) ell with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at this
    omega
  · have hsucc : i + 1 = ell := by omega
    rw [hsucc, Nat.mod_self] at this
    omega

theorem erdos1011_filterEdges_eq_indepMasks {s : Nat}
    (e1 e2 : List (Nat × Nat)) :
    erdos1011FilterEdges (erdos1011IndepMasks s e1) e2 =
      erdos1011IndepMasks s (e1 ++ e2) := by
  unfold erdos1011FilterEdges erdos1011IndepMasks
  rw [List.filter_filter]
  apply List.filter_congr
  intro m _
  simp [List.all_append, erdos1011ContainsPair, Bool.and_assoc,
    Bool.and_left_comm, Bool.and_comm]

/-- universe 인증서에서 surplus bound (공통형). -/
theorem erdos1011_surplus_le_of_spec {s ell q alpha : Nat}
    {U : List Nat} {prices : Nat → Nat → Nat × Nat}
    {classes bad : List (Nat × Nat)}
    {data : List (Nat × Nat × Nat × List (Nat × Nat))}
    (hUeq : U = erdos1011IndepMasks s (erdos1011CycleEdges ell))
    (hnodup : U.Nodup)
    (halpha : U.all (fun i => decide
      (erdos1011Weight16 i ≤ alpha ∧ i ≠ 0)) = true)
    (hbinom : ∀ rs js : Fin (s + 1), 1 ≤ js.val → js.val ≤ rs.val →
      (rs.val, js.val) ∉ classes →
      Erdos1011.Packing.Uniform.binomialRow s alpha rs.val js.val
        (prices rs.val js.val).1 (prices rs.val js.val).2 ≤
        erdos1011BoundSize s q rs.val)
    (hdata : data = erdos1011BadDataOf U prices bad)
    (hcomplete : ∀ r j, r < 2 ^ s → j ∈ U → j &&& r = j →
      (erdos1011Weight16 r, erdos1011Weight16 j) ∉ classes ∨
      (r, j) ∈ bad ∨
        erdos1011Row U r j
          (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
          (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 ≤
          erdos1011Bound s q r)
    (hw : ∀ m, m < 2 ^ s →
      erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hell : 2 ≤ ell) (hells : ell ≤ s)
    {K : SimpleGraph (Fin s)}
    (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    {A B : Finset (Finset (Fin s))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin s, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < s) (h2 : p.2 < s),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck data s q E = true) :
    Erdos1011.supportSurplus A B ≤ q := by
  have hu : ∀ i ∈ U, i < 2 ^ s := by
    intro i hi
    rw [hUeq] at hi
    exact (erdos1011_mem_indepMasks.mp hi).1
  have hα : ∀ i ∈ U, erdos1011Weight16 i ≤ alpha := by
    intro i hi
    exact (of_decide_eq_true
      (erdos1011_all_true halpha hi)).1
  have hU0 : ∀ i ∈ U, i ≠ 0 := by
    intro i hi
    exact (of_decide_eq_true
      (erdos1011_all_true halpha hi)).2
  have hsub : ∀ {F : Finset (Finset (Fin s))},
      (∀ I ∈ F, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin s))) →
      F ⊆ erdos1011DecodeFamily s
        (erdos1011FilterEdges U E).toFinset := by
    intro F hF
    have heq : erdos1011FilterEdges U E =
        erdos1011IndepMasks s (erdos1011CycleEdges ell ++ E) := by
      rw [hUeq, erdos1011_filterEdges_eq_indepMasks]
    rw [heq]
    apply erdos1011_subset_decodeFamily_indepMasks _ hF
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact erdos1011_cycle_adj_of_mem hell hells hcyc p hp
    · exact hE p hp
  apply erdos1011_surplus_le_of_row_cert
    (u := erdos1011FilterEdges U E)
    (List.Sublist.nodup List.filter_sublist hnodup)
    (fun i hi => hu i (List.Sublist.mem hi List.filter_sublist)) hw
    (hsub hA) (hsub hB) hcompat hcov
  intro r j hr hj hjr
  apply erdos1011_row_cert_of_complete_hit hnodup hu hw hα hU0
    _ hdata hcomplete hhit hr hj hjr
  intro rs js hrs hjpos hjs hclass
  exact hbinom ⟨rs, by omega⟩ ⟨js, by omega⟩ hjpos hjs hclass


/-- s=8, ℓ=7 universe 인증서: surplus≤30. -/
theorem erdos1011_surplus_le_U8L7
    {K : SimpleGraph (Fin 8)}
    (hcyc : Erdos1011.cycleGraph 8 7 ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 8, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 8) (h2 : p.2 < 8),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU8L7 8 30 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 30 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU8L7_eq]; rfl)
    erdos1011_univU8L7_nodup_check
    erdos1011_univU8L7_alpha_check
    erdos1011_binomU8L7
    erdos1011_badDataU8L7_eq
    (fun r j hr hj hjr => erdos1011_completeU8L7 hr hj hjr)
    erdos1011_weight16_eq_card_decode_8
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=8, ℓ=5 universe 인증서: surplus≤33. -/
theorem erdos1011_surplus_le_U8L5
    {K : SimpleGraph (Fin 8)}
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 8, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 8) (h2 : p.2 < 8),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU8L5 8 33 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 33 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU8L5_eq]; rfl)
    erdos1011_univU8L5_nodup_check
    erdos1011_univU8L5_alpha_check
    erdos1011_binomU8L5
    erdos1011_badDataU8L5_eq
    (fun r j hr hj hjr => erdos1011_completeU8L5 hr hj hjr)
    erdos1011_weight16_eq_card_decode_8
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=9, ℓ=7 universe 인증서: surplus≤43. -/
theorem erdos1011_surplus_le_U9L7
    {K : SimpleGraph (Fin 9)}
    (hcyc : Erdos1011.cycleGraph 9 7 ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 9) (h2 : p.2 < 9),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU9L7 9 43 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 43 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU9L7_eq]; rfl)
    erdos1011_univU9L7_nodup_check
    erdos1011_univU9L7_alpha_check
    erdos1011_binomU9L7
    erdos1011_badDataU9L7_eq
    (fun r j hr hj hjr => erdos1011_completeU9L7 hr hj hjr)
    erdos1011_weight16_eq_card_decode_9
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=9, ℓ=5 universe 인증서: surplus≤47. -/
theorem erdos1011_surplus_le_U9L5
    {K : SimpleGraph (Fin 9)}
    (hcyc : Erdos1011.cycleGraph 9 5 ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 9) (h2 : p.2 < 9),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU9L5 9 47 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 47 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU9L5_eq]; rfl)
    erdos1011_univU9L5_nodup_check
    erdos1011_univU9L5_alpha_check
    erdos1011_binomU9L5
    erdos1011_badDataU9L5_eq
    (fun r j hr hj hjr => erdos1011_completeU9L5 hr hj hjr)
    erdos1011_weight16_eq_card_decode_9
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=9, ℓ=9 universe 인증서: surplus≤39. -/
theorem erdos1011_surplus_le_U9L9
    {K : SimpleGraph (Fin 9)}
    (hcyc : Erdos1011.cycleGraph 9 9 ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 9) (h2 : p.2 < 9),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU9L9 9 39 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 39 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU9L9_eq]; rfl)
    erdos1011_univU9L9_nodup_check
    erdos1011_univU9L9_alpha_check
    erdos1011_binomU9L9
    erdos1011_badDataU9L9_eq
    (fun r j hr hj hjr => erdos1011_completeU9L9 hr hj hjr)
    erdos1011_weight16_eq_card_decode_9
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=7 universe 인증서: surplus≤59. -/
theorem erdos1011_surplus_le_U10L7
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L7 10 59 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 59 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L7_eq]; rfl)
    erdos1011_univU10L7_nodup_check
    erdos1011_univU10L7_alpha_check
    erdos1011_binomU10L7
    erdos1011_badDataU10L7_eq
    (fun r j hr hj hjr => erdos1011_completeU10L7 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=9 universe 인증서: surplus≤55. -/
theorem erdos1011_surplus_le_U10L9
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 9 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L9 10 55 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 55 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L9_eq]; rfl)
    erdos1011_univU10L9_nodup_check
    erdos1011_univU10L9_alpha_check
    erdos1011_binomU10L9
    erdos1011_badDataU10L9_eq
    (fun r j hr hj hjr => erdos1011_completeU10L9 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=5 universe 인증서: surplus≤63. -/
theorem erdos1011_surplus_le_U10L5
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5 10 63 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 63 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L5_eq]; rfl)
    erdos1011_univU10L5_nodup_check
    erdos1011_univU10L5_alpha_check
    erdos1011_binomU10L5
    erdos1011_badDataU10L5_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=9, ℓ=5 universe 인증서: surplus≤44. -/
theorem erdos1011_surplus_le_U9L5Ext
    {K : SimpleGraph (Fin 9)}
    (hcyc : Erdos1011.cycleGraph 9 5 ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 9) (h2 : p.2 < 9),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU9L5Ext 9 44 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 44 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU9L5Ext_eq]; rfl)
    erdos1011_univU9L5Ext_nodup_check
    erdos1011_univU9L5Ext_alpha_check
    erdos1011_binomU9L5Ext
    erdos1011_badDataU9L5Ext_eq
    (fun r j hr hj hjr => erdos1011_completeU9L5Ext hr hj hjr)
    erdos1011_weight16_eq_card_decode_9
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=5 universe 인증서: surplus≤60. -/
theorem erdos1011_surplus_le_U10L5Ext
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5Ext 10 60 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 60 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L5Ext_eq]; rfl)
    erdos1011_univU10L5Ext_nodup_check
    erdos1011_univU10L5Ext_alpha_check
    erdos1011_binomU10L5Ext
    erdos1011_badDataU10L5Ext_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5Ext hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=9, ℓ=7 universe 인증서: surplus≤40. -/
theorem erdos1011_surplus_le_U9L7Ext
    {K : SimpleGraph (Fin 9)}
    (hcyc : Erdos1011.cycleGraph 9 7 ≤ K)
    {A B : Finset (Finset (Fin 9))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 9)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 9, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 9) (h2 : p.2 < 9),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU9L7Ext 9 40 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 40 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU9L7Ext_eq]; rfl)
    erdos1011_univU9L7Ext_nodup_check
    erdos1011_univU9L7Ext_alpha_check
    erdos1011_binomU9L7Ext
    erdos1011_badDataU9L7Ext_eq
    (fun r j hr hj hjr => erdos1011_completeU9L7Ext hr hj hjr)
    erdos1011_weight16_eq_card_decode_9
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=7 universe 인증서: surplus≤56. -/
theorem erdos1011_surplus_le_U10L7Ext
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L7Ext 10 56 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 56 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L7Ext_eq]; rfl)
    erdos1011_univU10L7Ext_nodup_check
    erdos1011_univU10L7Ext_alpha_check
    erdos1011_binomU10L7Ext
    erdos1011_badDataU10L7Ext_eq
    (fun r j hr hj hjr => erdos1011_completeU10L7Ext hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=5 universe 인증서: surplus≤59. -/
theorem erdos1011_surplus_le_U10L5Ext3
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5Ext3 10 59 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 59 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L5Ext3_eq]; rfl)
    erdos1011_univU10L5Ext3_nodup_check
    erdos1011_univU10L5Ext3_alpha_check
    erdos1011_binomU10L5Ext3
    erdos1011_badDataU10L5Ext3_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5Ext3 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=5 universe 인증서: surplus≤58. -/
theorem erdos1011_surplus_le_U10L5Ext4
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5Ext4 10 58 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 58 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L5Ext4_eq]; rfl)
    erdos1011_univU10L5Ext4_nodup_check
    erdos1011_univU10L5Ext4_alpha_check
    erdos1011_binomU10L5Ext4
    erdos1011_badDataU10L5Ext4_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5Ext4 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=10, ℓ=5 universe 인증서: surplus≤56. -/
theorem erdos1011_surplus_le_U10L5Ext6
    {K : SimpleGraph (Fin 10)}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    {A B : Finset (Finset (Fin 10))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 10)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 10, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 10) (h2 : p.2 < 10),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU10L5Ext6 10 56 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 56 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU10L5Ext6_eq]; rfl)
    erdos1011_univU10L5Ext6_nodup_check
    erdos1011_univU10L5Ext6_alpha_check
    erdos1011_binomU10L5Ext6
    erdos1011_badDataU10L5Ext6_eq
    (fun r j hr hj hjr => erdos1011_completeU10L5Ext6 hr hj hjr)
    erdos1011_weight16_eq_card_decode_10
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=8, ℓ=5 universe 인증서: surplus≤32. -/
theorem erdos1011_surplus_le_U8L5Q32
    {K : SimpleGraph (Fin 8)}
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 8, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 8) (h2 : p.2 < 8),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU8L5Q32 8 32 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 32 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU8L5Q32_eq]; rfl)
    erdos1011_univU8L5Q32_nodup_check
    erdos1011_univU8L5Q32_alpha_check
    erdos1011_binomU8L5Q32
    erdos1011_badDataU8L5Q32_eq
    (fun r j hr hj hjr => erdos1011_completeU8L5Q32 hr hj hjr)
    erdos1011_weight16_eq_card_decode_8
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=8, ℓ=5 universe 인증서: surplus≤31. -/
theorem erdos1011_surplus_le_U8L5Q31A
    {K : SimpleGraph (Fin 8)}
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 8, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 8) (h2 : p.2 < 8),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU8L5Q31A 8 31 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 31 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU8L5Q31A_eq]; rfl)
    erdos1011_univU8L5Q31A_nodup_check
    erdos1011_univU8L5Q31A_alpha_check
    erdos1011_binomU8L5Q31A
    erdos1011_badDataU8L5Q31A_eq
    (fun r j hr hj hjr => erdos1011_completeU8L5Q31A hr hj hjr)
    erdos1011_weight16_eq_card_decode_8
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit


/-- s=8, ℓ=5 universe 인증서: surplus≤31. -/
theorem erdos1011_surplus_le_U8L5Q31B
    {K : SimpleGraph (Fin 8)}
    (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    {A B : Finset (Finset (Fin 8))}
    (hA : ∀ I ∈ A, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hB : ∀ I ∈ B, I.Nonempty ∧ K.IsIndepSet (I : Set (Fin 8)))
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcov : ∀ v : Fin 8, ∃ J ∈ B, v ∈ J)
    {E : List (Nat × Nat)}
    (hE : ∀ p ∈ E, ∀ (h1 : p.1 < 8) (h2 : p.2 < 8),
      K.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hhit : erdos1011HitDataCheck erdos1011BadDataU8L5Q31B 8 31 E =
      true) :
    Erdos1011.supportSurplus A B ≤ 31 :=
  erdos1011_surplus_le_of_spec
    (by rw [erdos1011_univU8L5Q31B_eq]; rfl)
    erdos1011_univU8L5Q31B_nodup_check
    erdos1011_univU8L5Q31B_alpha_check
    erdos1011_binomU8L5Q31B
    erdos1011_badDataU8L5Q31B_eq
    (fun r j hr hj hjr => erdos1011_completeU8L5Q31B hr hj hjr)
    erdos1011_weight16_eq_card_decode_8
    (by norm_num) (by norm_num) hcyc hA hB hcompat hcov hE hhit
