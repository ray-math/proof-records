import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range392Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range392Table : List Erdos1011PriceWitness := [
  ⟨392, 8, 10, 10, 30⟩,
  ⟨392, 128, 10, 10, 30⟩,
  ⟨392, 136, 10, 10, 40⟩,
  ⟨392, 256, 10, 10, 30⟩,
  ⟨392, 264, 10, 10, 40⟩,
  ⟨392, 384, 8, 10, 40⟩,
  ⟨392, 392, 0, 10, 30⟩,
  ⟨393, 1, 10, 8, 40⟩,
  ⟨393, 8, 10, 8, 40⟩,
  ⟨393, 9, 10, 10, 60⟩,
  ⟨393, 128, 10, 10, 40⟩,
  ⟨393, 129, 10, 10, 60⟩,
  ⟨393, 136, 10, 10, 60⟩,
  ⟨393, 137, 10, 10, 60⟩,
  ⟨393, 256, 10, 10, 40⟩,
  ⟨393, 257, 10, 10, 60⟩,
  ⟨393, 264, 10, 10, 60⟩,
  ⟨393, 265, 10, 10, 60⟩,
  ⟨393, 384, 8, 10, 56⟩,
  ⟨393, 385, 8, 10, 56⟩,
  ⟨393, 392, 8, 10, 56⟩,
  ⟨393, 393, 0, 10, 40⟩,
  ⟨394, 2, 10, 8, 40⟩,
  ⟨394, 8, 10, 8, 40⟩,
  ⟨394, 10, 10, 10, 60⟩,
  ⟨394, 128, 10, 10, 40⟩,
  ⟨394, 130, 10, 10, 60⟩,
  ⟨394, 136, 10, 10, 60⟩,
  ⟨394, 138, 10, 10, 60⟩,
  ⟨394, 256, 10, 10, 40⟩,
  ⟨394, 258, 10, 10, 60⟩,
  ⟨394, 264, 10, 10, 60⟩,
  ⟨394, 266, 10, 10, 60⟩,
  ⟨394, 384, 8, 10, 56⟩,
  ⟨394, 386, 8, 10, 56⟩,
  ⟨394, 392, 8, 10, 56⟩,
  ⟨394, 394, 0, 10, 40⟩,
  ⟨395, 1, 10, 8, 50⟩,
  ⟨395, 2, 10, 8, 50⟩,
  ⟨395, 8, 10, 6, 48⟩,
  ⟨395, 9, 10, 8, 80⟩,
  ⟨395, 10, 10, 8, 80⟩,
  ⟨395, 128, 10, 10, 50⟩,
  ⟨395, 129, 8, 10, 80⟩,
  ⟨395, 130, 8, 10, 80⟩,
  ⟨395, 136, 10, 10, 80⟩,
  ⟨395, 137, 8, 10, 90⟩,
  ⟨395, 138, 8, 10, 90⟩,
  ⟨395, 256, 10, 10, 50⟩,
  ⟨395, 257, 8, 10, 80⟩,
  ⟨395, 258, 8, 10, 80⟩,
  ⟨395, 264, 10, 10, 80⟩,
  ⟨395, 265, 8, 10, 90⟩,
  ⟨395, 266, 8, 10, 90⟩,
  ⟨395, 384, 8, 10, 72⟩,
  ⟨395, 385, 6, 10, 80⟩,
  ⟨395, 386, 6, 10, 80⟩,
  ⟨395, 392, 8, 10, 82⟩,
  ⟨395, 393, 8, 10, 74⟩,
  ⟨395, 394, 8, 10, 74⟩,
  ⟨396, 4, 10, 10, 40⟩,
  ⟨396, 8, 10, 10, 40⟩,
  ⟨396, 128, 10, 10, 40⟩,
  ⟨396, 132, 10, 10, 60⟩,
  ⟨396, 136, 10, 10, 60⟩,
  ⟨396, 256, 10, 10, 40⟩,
  ⟨396, 260, 10, 10, 60⟩,
  ⟨396, 264, 10, 10, 60⟩,
  ⟨396, 384, 8, 10, 60⟩,
  ⟨396, 388, 8, 10, 58⟩,
  ⟨396, 392, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range392Keys : erdos1011PriceS10A5L5Range392Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range392Domain 392 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range392Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range392Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range392 {R J : Nat}
    (hR : 392 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range392Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range392Keys erdos1011PriceS10A5L5Range392Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range392
