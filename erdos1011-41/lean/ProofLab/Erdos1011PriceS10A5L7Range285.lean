import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range285Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range285Table : List Erdos1011PriceWitness := [
  ⟨285, 1, 10, 6, 48⟩,
  ⟨285, 4, 10, 8, 48⟩,
  ⟨285, 5, 8, 8, 76⟩,
  ⟨285, 8, 8, 10, 48⟩,
  ⟨285, 9, 8, 10, 74⟩,
  ⟨285, 16, 8, 8, 50⟩,
  ⟨285, 17, 8, 8, 74⟩,
  ⟨285, 20, 8, 8, 76⟩,
  ⟨285, 21, 8, 10, 86⟩,
  ⟨285, 256, 8, 10, 48⟩,
  ⟨285, 257, 8, 10, 74⟩,
  ⟨285, 260, 8, 10, 74⟩,
  ⟨285, 261, 8, 10, 84⟩,
  ⟨285, 264, 8, 10, 70⟩,
  ⟨285, 265, 8, 10, 80⟩,
  ⟨285, 272, 8, 10, 72⟩,
  ⟨285, 273, 8, 10, 82⟩,
  ⟨285, 276, 8, 10, 82⟩,
  ⟨285, 277, 8, 10, 76⟩,
  ⟨286, 2, 8, 8, 46⟩,
  ⟨286, 4, 8, 8, 46⟩,
  ⟨286, 8, 8, 8, 46⟩,
  ⟨286, 10, 8, 10, 72⟩,
  ⟨286, 16, 8, 8, 46⟩,
  ⟨286, 18, 8, 8, 72⟩,
  ⟨286, 20, 8, 10, 72⟩,
  ⟨286, 256, 8, 8, 46⟩,
  ⟨286, 258, 8, 10, 72⟩,
  ⟨286, 260, 8, 10, 70⟩,
  ⟨286, 264, 8, 10, 70⟩,
  ⟨286, 266, 8, 10, 80⟩,
  ⟨286, 272, 8, 10, 72⟩,
  ⟨286, 274, 8, 10, 82⟩,
  ⟨286, 276, 8, 10, 80⟩,
  ⟨287, 1, 8, 6, 48⟩,
  ⟨287, 2, 8, 8, 48⟩,
  ⟨287, 4, 8, 8, 48⟩,
  ⟨287, 5, 6, 8, 80⟩,
  ⟨287, 8, 8, 8, 48⟩,
  ⟨287, 9, 6, 8, 80⟩,
  ⟨287, 10, 6, 8, 80⟩,
  ⟨287, 16, 8, 6, 48⟩,
  ⟨287, 17, 6, 8, 80⟩,
  ⟨287, 18, 6, 8, 80⟩,
  ⟨287, 20, 6, 8, 80⟩,
  ⟨287, 21, 6, 8, 96⟩,
  ⟨287, 256, 8, 8, 48⟩,
  ⟨287, 257, 6, 8, 80⟩,
  ⟨287, 258, 6, 8, 80⟩,
  ⟨287, 260, 6, 8, 80⟩,
  ⟨287, 261, 6, 10, 94⟩,
  ⟨287, 264, 6, 8, 80⟩,
  ⟨287, 265, 6, 10, 94⟩,
  ⟨287, 266, 6, 10, 92⟩,
  ⟨287, 272, 6, 8, 80⟩,
  ⟨287, 273, 6, 8, 96⟩,
  ⟨287, 274, 6, 10, 94⟩,
  ⟨287, 276, 6, 10, 94⟩,
  ⟨287, 277, 6, 10, 96⟩,
  ⟨288, 32, 10, 10, 20⟩,
  ⟨288, 256, 10, 10, 20⟩,
  ⟨288, 288, 0, 10, 20⟩,
  ⟨289, 1, 10, 8, 30⟩,
  ⟨289, 32, 10, 8, 30⟩,
  ⟨289, 33, 10, 10, 40⟩,
  ⟨289, 256, 8, 10, 30⟩,
  ⟨289, 257, 8, 10, 38⟩,
  ⟨289, 288, 8, 10, 38⟩,
  ⟨289, 289, 0, 10, 30⟩,
  ⟨290, 2, 10, 10, 30⟩,
  ⟨290, 32, 10, 10, 30⟩,
  ⟨290, 34, 10, 10, 40⟩,
  ⟨290, 256, 10, 10, 30⟩,
  ⟨290, 258, 8, 10, 40⟩,
  ⟨290, 288, 8, 10, 40⟩,
  ⟨290, 290, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range285Keys : erdos1011PriceS10A5L7Range285Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range285Domain 285 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range285Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range285Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range285 {R J : Nat}
    (hR : 285 ≤ R ∧ R < 291) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range285Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range285Keys erdos1011PriceS10A5L7Range285Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range285
