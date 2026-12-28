import ProofLab.Erdos1011N41StructuredAllRows
namespace ProofLab.Erdos1011N41

theorem structured_inter_index_lt (I : Nat) (U : List Nat) (n j : Nat)
    (h : j ∈ erdos1011InterOf I U n) : j < n + U.length := by
  induction U generalizing n with
  | nil => simp [erdos1011InterOf] at h
  | cons u U ih =>
    simp only [erdos1011InterOf] at h
    split at h
    · rcases List.mem_cons.mp h with hn | hr
      · simp [hn]
      · have hlt := ih (n+1) hr
        simp only [List.length_cons]
        omega
    · have hlt := ih (n+1) h
      simp only [List.length_cons]
      omega

set_option maxHeartbeats 2000000 in
theorem structured_zero_rows_index_bound {s t S Wprime capA capB : Nat}
    {U fams Fprime excF : List Nat}
    (hz : (Wprime-t)-excF.sum = 0)
    (r : Erdos1011Row)
    (hr : r ∈ erdos1011StructuredRowsData s (erdos1011ModelDataOfU U) U.length
      fams t S Wprime Fprime excF capA capB)
    (p : Nat × Int) (hp : p ∈ r.coeffs) : p.1 < 3 * U.length := by
  have hdidx (d : Nat × Nat × List Nat × Nat)
      (hd : d ∈ erdos1011ModelDataOfU U) : d.1 < U.length := (modelData_mem_index hd).1
  have hinter (d : Nat × Nat × List Nat × Nat)
      (hd : d ∈ erdos1011ModelDataOfU U) (j : Nat)
      (hj : j ∈ d.2.2.1) : j < U.length := by
    rw [modelDataAux_mem_inter hd] at hj
    simpa using structured_inter_index_lt d.2.1 U 0 j hj
  unfold erdos1011StructuredRowsData at hr
  simp only [hz,beq_self_eq_true,ite_true,List.append_nil,List.mem_append] at hr
  rcases hr with ((((((((hdc | hc) | hcov) | hrain) | hP) | hwt) | hti) | hcovS) | heq) | hmin
  · obtain ⟨d, hd, hrow⟩ := List.mem_flatMap.mp hdc
    have hi := hdidx d hd
    have hj := hinter d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with hrow | hrow | hrow | hrow <;> subst r
    all_goals
      simp only [Erdos1011Row.coeffs,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_map] at hp
      grind
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with hc | hc | hc | hc <;> subst r
    all_goals
      simp only [Erdos1011Row.coeffs,List.mem_map] at hp
      obtain ⟨d,hd,hp⟩ := hp
      have hi := hdidx d hd
      subst p
      simp only [Prod.fst]
      omega
  · obtain ⟨v,hv,hrow⟩ := List.mem_flatMap.mp hcov
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with hrow | hrow <;> subst r
    all_goals
      simp only [Erdos1011Row.coeffs,List.mem_filterMap] at hp
      obtain ⟨d,hd,hp⟩ := hp
      have hi := hdidx d hd
      split at hp
      · have he := Option.some.inj hp
        subst p
        simp only [Prod.fst]
        omega
      · simp at hp
  · obtain ⟨fam,hf,hrow⟩ := List.mem_flatMap.mp hrain
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
    rcases hrow with hrow | hrow <;> subst r
    all_goals
      simp only [Erdos1011Row.coeffs,List.mem_map,List.mem_filter,List.mem_range] at hp
      obtain ⟨j,⟨hj,_⟩,hp⟩ := hp
      subst p
      simp only [Prod.fst]
      omega
  · obtain ⟨d,hd,hrow⟩ := List.mem_map.mp hP
    have hi := hdidx d hd
    subst r
    simp only [Erdos1011Row.coeffs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h | h <;> subst p <;> simp only [Prod.fst] <;> omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hwt
    subst r
    simp only [Erdos1011Row.coeffs,List.mem_map] at hp
    obtain ⟨d,hd,hp⟩ := hp
    have hi := hdidx d hd
    subst p
    simp only [Prod.fst]
    omega
  · obtain ⟨d,hd,hrow⟩ := List.mem_flatMap.mp hti
    have hi := hdidx d hd
    have hj := hinter d hd
    cases hlookup : (Fprime.zip excF).lookup d.2.1 <;> simp only [hlookup] at hrow
    · split at hrow
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
        rcases hrow with hrow | hrow <;> subst r
        all_goals
          simp only [Erdos1011Row.coeffs,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
          grind
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
        rcases hrow with hrow | hrow <;> subst r
        all_goals
          simp only [Erdos1011Row.coeffs,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
          grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hrow
      rcases hrow with hrow | hrow | hrow <;> subst r
      all_goals
        simp only [Erdos1011Row.coeffs,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
        grind
  · obtain ⟨v,hv,hrow⟩ := List.mem_map.mp hcovS
    subst r
    simp only [Erdos1011Row.coeffs,List.mem_filterMap] at hp
    obtain ⟨d,hd,hp⟩ := hp
    have hi := hdidx d hd
    split at hp
    · have he := Option.some.inj hp
      subst p
      simp only [Prod.fst]
      omega
    · simp at hp
  · obtain ⟨d,hd,hrow⟩ := List.mem_map.mp heq
    have hi := hdidx d hd
    have hj := hinter d hd
    subst r
    simp only [Erdos1011Row.coeffs,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_map] at hp
    grind
  · obtain ⟨d,hd,hrow⟩ := List.mem_map.mp hmin
    have hi := hdidx d hd
    have hj := hinter d hd
    subst r
    simp only [Erdos1011Row.coeffs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_filter] at hp
    grind

#print axioms structured_inter_index_lt
#print axioms structured_zero_rows_index_bound
end ProofLab.Erdos1011N41
