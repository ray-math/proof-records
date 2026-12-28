import ProofLab.Erdos1011N41StructuredTight
import ProofLab.Erdos1011N41StructuredRain

namespace ProofLab.Erdos1011N41

def structuredHits (F : Finset Nat) (I : Nat) : Int :=
   ∑ J ∈ F, (if I &&& J != 0 then (1 : Int) else 0)

def structuredSubSMask (U : List Nat) (S : Nat) : Nat :=
  (erdos1011ModelDataOfU U).foldl (fun acc d =>
    if (d.2.1 ^^^ (d.2.1 &&& S)) == 0 then acc + 2 ^ d.1 else acc) 0

structure StructuredZeroExcessHyp (s : Nat) (U fams : List Nat) (t S Wprime : Nat)
    (Fprime excF : List Nat) (capA capB : Nat) (A B P : Finset Nat) : Prop where
  nodup : U.Nodup
  memA : ∀ I ∈ A, I ∈ U
  memB : ∀ I ∈ B, I ∈ U
  memP : ∀ I ∈ P, I ∈ U
  zero : (Wprime - t) - excF.sum = 0
  degreeA : ∀ I ∈ A, (erdos1011Weight16 I : Int) ≤ structuredHits B I
  degreeB : ∀ I ∈ B, (erdos1011Weight16 I : Int) ≤ structuredHits A I
  capA' : A.card ≤ capA
  capB' : B.card ≤ capB
  hitCapA : ∀ I ∈ U, structuredHits A I ≤ capA
  hitCapB : ∀ I ∈ U, structuredHits B I ≤ capB
  wtA : (t : Int) ≤ ∑ I ∈ A, (erdos1011Weight16 I : Int)
  wtB : (t : Int) ≤ ∑ I ∈ B, (erdos1011Weight16 I : Int)
  covA : ∀ v < s, 1 ≤ (A.filter fun I => I.testBit v = true).card
  covB : ∀ v < s, 1 ≤ (B.filter fun I => I.testBit v = true).card
  rainA : ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ A
  rainB : ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ B
  subsetP : P ⊆ A
  wtP : (∑ I ∈ P, (erdos1011Weight16 I : Int)) = Wprime
  dom : ∀ I ∈ B, (erdos1011Weight16 I : Int) ≤ structuredHits P I
  excMember : ∀ I ∈ U, ∀ e, (Fprime.zip excF).lookup I = some e → I ∈ B
  excHits : ∀ I ∈ U, ∀ e, (Fprime.zip excF).lookup I = some e →
      structuredHits P I = (erdos1011Weight16 I + e : Int)
  nonSubS : ∀ I ∈ U, (Fprime.zip excF).lookup I = none →
      (I ^^^ (I &&& S)) != 0 → I ∉ B
  tight : ∀ I ∈ B, (Fprime.zip excF).lookup I = none →
      (I ^^^ (I &&& S)) = 0 → structuredHits P I ≤ erdos1011Weight16 I
  hitBig : ∀ I ∈ U, structuredHits P I ≤ (erdos1011Weight16 I : Int) + (max (max (U.length : Int) (capA : Int)) (capB : Int))
  covS : ∀ v < s, S.testBit v = true →
      1 ≤ (B.filter fun I => ((I ^^^ (I &&& S)) == 0 && I.testBit v) = true).card
  eq : ∀ I ∈ A, I ∉ P → structuredHits B I ≤ erdos1011Weight16 I
  hitBigB : ∀ I ∈ U, structuredHits B I ≤ (max (max (U.length : Int) (capA : Int)) (capB : Int))
  minWit : ∀ d ∈ erdos1011ModelDataOfU U, d.2.1 ∈ P →
     ∃ j, j ∈ d.2.2.1 ∧ j < U.length ∧ (structuredSubSMask U S).testBit j = true ∧ U[j]! ∈ B

theorem modelData_mask_mem {U : List Nat} {d : Nat × Nat × List Nat × Nat}
    (hd : d ∈ erdos1011ModelDataOfU U) : d.2.1 ∈ U := by
  obtain ⟨hj, he⟩ := modelData_mem_index hd
  rw [← he, getElem!_pos U d.1 hj]
  exact List.getElem_mem _

theorem structured_zero_excess_all_rows {s : Nat} {U fams : List Nat} {t S Wprime : Nat}
    {Fprime excF : List Nat} {capA capB : Nat} {A B P : Finset Nat}
    (h : StructuredZeroExcessHyp s U fams t S Wprime Fprime excF capA capB A B P) :
    ∀ r ∈ erdos1011StructuredRowsData s (erdos1011ModelDataOfU U) U.length
      fams t S Wprime Fprime excF capA capB, r.Satisfies (structuredIndVal U A B P) := by
  intro r hr
  unfold erdos1011StructuredRowsData at hr
  simp only [h.zero, beq_self_eq_true, ite_true, List.append_nil] at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((((((hdc | hc) | hcov) | hrain) | hp) | hwt) | hti) | hcovS) | heq) | hmin
  · obtain ⟨d, hd, hrow⟩ := List.mem_flatMap.mp hdc
    have hm := modelData_mask_mem hd
    exact structured_dc_rows h.nodup h.memA h.memB hd
      (fun hi => h.degreeA d.2.1 hi) (fun hi => h.degreeB d.2.1 hi)
      (h.hitCapA d.2.1 hm) (h.hitCapB d.2.1 hm) r hrow
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc | hc <;> subst r
    · exact structuredCapA_row h.nodup h.memA h.capA'
    · exact structuredCapB_row h.nodup h.memB h.capB'
    · exact structuredWeightA_row h.nodup h.memA h.wtA
    · exact structuredWeightB_row h.nodup h.memB h.wtB
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hcov
    have hv' := List.mem_range.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr <;> subst r
    · exact structured_coverageA_row h.nodup h.memA (fun I => I.testBit v) (h.covA v hv')
    · exact structured_coverageB_row h.nodup h.memB (fun I => I.testBit v) (h.covB v hv')
  · obtain ⟨fam, hf, hr⟩ := List.mem_flatMap.mp hrain
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr <;> subst r
    · exact structured_rainbowA_row U A B P fam (h.rainA fam hf)
    · exact structured_rainbowB_row U A B P fam (h.rainB fam hf)
  · obtain ⟨d, hd, he⟩ := List.mem_map.mp hp
    rw [← he]
    exact structured_p_subset_row h.subsetP hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwt
    subst r
    exact structuredWeightP_row h.nodup h.memP h.wtP
  · obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp hti
    have hm := modelData_mask_mem hd
    have hdom := structured_dominate_row (A := A) h.nodup h.memP hd (fun hi => h.dom d.2.1 hi)
    cases he : (Fprime.zip excF).lookup d.2.1 with
    | some exc =>
      rw [he] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | hr | hr <;> subst r
      · exact hdom
      · exact (structured_B_fixed_rows (A := A) (P := P) hd).1 (h.excMember d.2.1 hm exc he)
      · exact structured_exact_hits_row h.nodup h.memP hd exc (h.excHits d.2.1 hm exc he)
    | none =>
      rw [he] at hr
      by_cases hn : (d.2.1 ^^^ (d.2.1 &&& S)) != 0
      · simp only [hn, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | hr <;> subst r
        · exact hdom
        · exact (structured_B_fixed_rows (A := A) (P := P) hd).2 (h.nonSubS d.2.1 hm he hn)
      · simp only [ite_eq_right hn, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with hr | hr <;> subst r
        · exact hdom
        · have hz : (d.2.1 ^^^ (d.2.1 &&& S)) = 0 := by simpa using hn
          exact structured_zero_excess_tight_row h.nodup h.memP hd
            (max (max (U.length : Int) (capA : Int)) (capB : Int)) (fun hi => h.tight d.2.1 hi he hz) (h.hitBig d.2.1 hm)
  · obtain ⟨v, hv, he⟩ := List.mem_map.mp hcovS
    rw [← he]
    have hv' := List.mem_filter.mp hv
    exact structured_coverageB_row h.nodup h.memB
      (fun I => (I ^^^ (I &&& S)) == 0 && I.testBit v) (h.covS v (List.mem_range.mp hv'.1) hv'.2)
  · obtain ⟨d, hd, he⟩ := List.mem_map.mp heq
    rw [← he]
    exact structured_equality_row h.nodup h.memB hd
      (max (max (U.length : Int) (capA : Int)) (capB : Int)) h.subsetP
      (fun ha hp => h.eq d.2.1 ha hp) (h.hitBigB d.2.1 (modelData_mask_mem hd))
  · obtain ⟨d, hd, he⟩ := List.mem_map.mp hmin
    rw [← he]
    exact structured_minimal_row U A B P hd (structuredSubSMask U S) (h.minWit d hd)

#print axioms modelData_mask_mem
#print axioms structured_zero_excess_all_rows
end ProofLab.Erdos1011N41
