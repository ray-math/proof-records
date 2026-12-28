import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range768Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range768Table : List Erdos1011PriceWitness := [
  ⟨768, 256, 10, 10, 20⟩,
  ⟨768, 512, 10, 10, 20⟩,
  ⟨768, 768, 0, 10, 20⟩,
  ⟨769, 1, 10, 10, 30⟩,
  ⟨769, 256, 10, 10, 30⟩,
  ⟨769, 257, 10, 10, 40⟩,
  ⟨769, 512, 10, 10, 30⟩,
  ⟨769, 513, 10, 10, 40⟩,
  ⟨769, 768, 8, 10, 40⟩,
  ⟨769, 769, 0, 10, 30⟩,
  ⟨770, 2, 10, 10, 30⟩,
  ⟨770, 256, 10, 10, 30⟩,
  ⟨770, 258, 10, 10, 40⟩,
  ⟨770, 512, 10, 10, 30⟩,
  ⟨770, 514, 10, 10, 40⟩,
  ⟨770, 768, 8, 10, 40⟩,
  ⟨770, 770, 0, 10, 30⟩,
  ⟨771, 1, 10, 10, 40⟩,
  ⟨771, 2, 10, 10, 40⟩,
  ⟨771, 256, 10, 10, 40⟩,
  ⟨771, 257, 10, 10, 60⟩,
  ⟨771, 258, 10, 10, 60⟩,
  ⟨771, 512, 10, 10, 40⟩,
  ⟨771, 513, 10, 10, 60⟩,
  ⟨771, 514, 10, 10, 60⟩,
  ⟨771, 768, 8, 10, 60⟩,
  ⟨771, 769, 8, 10, 58⟩,
  ⟨771, 770, 8, 10, 58⟩,
  ⟨772, 4, 10, 10, 30⟩,
  ⟨772, 256, 10, 10, 30⟩,
  ⟨772, 260, 10, 10, 40⟩,
  ⟨772, 512, 10, 10, 30⟩,
  ⟨772, 516, 10, 10, 40⟩,
  ⟨772, 768, 8, 10, 40⟩,
  ⟨772, 772, 0, 10, 30⟩,
  ⟨773, 1, 10, 8, 40⟩,
  ⟨773, 4, 10, 8, 40⟩,
  ⟨773, 5, 10, 10, 60⟩,
  ⟨773, 256, 10, 10, 40⟩,
  ⟨773, 257, 10, 10, 60⟩,
  ⟨773, 260, 10, 10, 60⟩,
  ⟨773, 261, 10, 10, 60⟩,
  ⟨773, 512, 10, 10, 40⟩,
  ⟨773, 513, 10, 10, 60⟩,
  ⟨773, 516, 10, 10, 60⟩,
  ⟨773, 517, 10, 10, 60⟩,
  ⟨773, 768, 8, 10, 56⟩,
  ⟨773, 769, 8, 10, 56⟩,
  ⟨773, 772, 8, 10, 56⟩,
  ⟨773, 773, 0, 10, 40⟩,
  ⟨774, 2, 10, 10, 40⟩,
  ⟨774, 4, 10, 10, 40⟩,
  ⟨774, 256, 10, 10, 40⟩,
  ⟨774, 258, 10, 10, 60⟩,
  ⟨774, 260, 10, 10, 60⟩,
  ⟨774, 512, 10, 10, 40⟩,
  ⟨774, 514, 10, 10, 60⟩,
  ⟨774, 516, 10, 10, 60⟩,
  ⟨774, 768, 8, 10, 60⟩,
  ⟨774, 770, 8, 10, 58⟩,
  ⟨774, 772, 8, 10, 58⟩,
  ⟨775, 1, 10, 8, 50⟩,
  ⟨775, 2, 10, 10, 50⟩,
  ⟨775, 4, 10, 8, 50⟩,
  ⟨775, 5, 8, 10, 80⟩,
  ⟨775, 256, 10, 10, 50⟩,
  ⟨775, 257, 8, 10, 78⟩,
  ⟨775, 258, 8, 10, 76⟩,
  ⟨775, 260, 8, 10, 78⟩,
  ⟨775, 261, 8, 10, 86⟩,
  ⟨775, 512, 10, 10, 50⟩,
  ⟨775, 513, 8, 10, 78⟩,
  ⟨775, 514, 8, 10, 76⟩,
  ⟨775, 516, 8, 10, 78⟩,
  ⟨775, 517, 8, 10, 86⟩,
  ⟨775, 768, 8, 10, 76⟩,
  ⟨775, 769, 8, 10, 84⟩,
  ⟨775, 770, 8, 10, 82⟩,
  ⟨775, 772, 8, 10, 84⟩,
  ⟨775, 773, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range768Keys : erdos1011PriceS10A5L5Range768Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range768Domain 768 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range768Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range768Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range768 {R J : Nat}
    (hR : 768 ≤ R ∧ R < 776) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range768Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range768Keys erdos1011PriceS10A5L5Range768Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range768
