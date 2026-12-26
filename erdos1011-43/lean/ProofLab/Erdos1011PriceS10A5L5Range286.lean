import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range286Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range286Table : List Erdos1011PriceWitness := [
  ⟨286, 2, 10, 8, 50⟩,
  ⟨286, 4, 10, 10, 50⟩,
  ⟨286, 8, 10, 10, 50⟩,
  ⟨286, 10, 10, 10, 80⟩,
  ⟨286, 16, 10, 8, 50⟩,
  ⟨286, 18, 10, 10, 80⟩,
  ⟨286, 20, 10, 10, 80⟩,
  ⟨286, 256, 10, 10, 50⟩,
  ⟨286, 258, 10, 10, 80⟩,
  ⟨286, 260, 10, 10, 80⟩,
  ⟨286, 264, 10, 10, 80⟩,
  ⟨286, 266, 8, 10, 90⟩,
  ⟨286, 272, 10, 10, 80⟩,
  ⟨286, 274, 10, 10, 90⟩,
  ⟨286, 276, 8, 10, 90⟩,
  ⟨287, 1, 8, 8, 60⟩,
  ⟨287, 2, 8, 8, 60⟩,
  ⟨287, 4, 8, 8, 60⟩,
  ⟨287, 5, 8, 10, 92⟩,
  ⟨287, 8, 8, 8, 60⟩,
  ⟨287, 9, 8, 10, 92⟩,
  ⟨287, 10, 8, 10, 92⟩,
  ⟨287, 16, 8, 8, 60⟩,
  ⟨287, 18, 8, 10, 92⟩,
  ⟨287, 20, 8, 10, 92⟩,
  ⟨287, 256, 8, 8, 60⟩,
  ⟨287, 257, 8, 10, 92⟩,
  ⟨287, 258, 8, 10, 92⟩,
  ⟨287, 260, 8, 10, 92⟩,
  ⟨287, 261, 8, 10, 108⟩,
  ⟨287, 264, 8, 10, 92⟩,
  ⟨287, 265, 8, 10, 108⟩,
  ⟨287, 266, 8, 10, 108⟩,
  ⟨287, 272, 8, 10, 92⟩,
  ⟨287, 274, 8, 10, 108⟩,
  ⟨287, 276, 8, 10, 108⟩,
  ⟨288, 32, 10, 10, 20⟩,
  ⟨288, 256, 10, 10, 20⟩,
  ⟨288, 288, 0, 10, 20⟩,
  ⟨289, 1, 10, 10, 30⟩,
  ⟨289, 32, 10, 10, 30⟩,
  ⟨289, 33, 10, 10, 40⟩,
  ⟨289, 256, 10, 10, 30⟩,
  ⟨289, 257, 10, 10, 40⟩,
  ⟨289, 288, 8, 10, 40⟩,
  ⟨289, 289, 0, 10, 30⟩,
  ⟨290, 2, 10, 10, 30⟩,
  ⟨290, 32, 10, 10, 30⟩,
  ⟨290, 34, 10, 10, 40⟩,
  ⟨290, 256, 10, 10, 30⟩,
  ⟨290, 258, 10, 10, 40⟩,
  ⟨290, 288, 8, 10, 40⟩,
  ⟨290, 290, 0, 10, 30⟩,
  ⟨291, 1, 10, 10, 40⟩,
  ⟨291, 2, 10, 10, 40⟩,
  ⟨291, 32, 10, 10, 40⟩,
  ⟨291, 33, 10, 10, 60⟩,
  ⟨291, 34, 10, 10, 60⟩,
  ⟨291, 256, 10, 10, 40⟩,
  ⟨291, 257, 10, 10, 60⟩,
  ⟨291, 258, 10, 10, 60⟩,
  ⟨291, 288, 8, 10, 60⟩,
  ⟨291, 289, 8, 10, 58⟩,
  ⟨291, 290, 8, 10, 58⟩,
  ⟨292, 4, 10, 10, 30⟩,
  ⟨292, 32, 10, 10, 30⟩,
  ⟨292, 36, 10, 10, 40⟩,
  ⟨292, 256, 10, 10, 30⟩,
  ⟨292, 260, 10, 10, 40⟩,
  ⟨292, 288, 8, 10, 40⟩,
  ⟨292, 292, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range286Keys : erdos1011PriceS10A5L5Range286Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range286Domain 286 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range286Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range286Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range286 {R J : Nat}
    (hR : 286 ≤ R ∧ R < 293) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range286Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range286Keys erdos1011PriceS10A5L5Range286Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range286
