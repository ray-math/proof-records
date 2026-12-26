import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range512Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range512Table : List Erdos1011PriceWitness := [
  ⟨512, 512, 0, 10, 10⟩,
  ⟨513, 1, 10, 10, 20⟩,
  ⟨513, 512, 10, 10, 20⟩,
  ⟨513, 513, 0, 10, 20⟩,
  ⟨514, 2, 10, 10, 20⟩,
  ⟨514, 512, 10, 10, 20⟩,
  ⟨514, 514, 0, 10, 20⟩,
  ⟨515, 1, 10, 10, 30⟩,
  ⟨515, 2, 10, 10, 30⟩,
  ⟨515, 512, 10, 10, 30⟩,
  ⟨515, 513, 10, 10, 40⟩,
  ⟨515, 514, 10, 10, 40⟩,
  ⟨516, 4, 10, 10, 20⟩,
  ⟨516, 512, 10, 10, 20⟩,
  ⟨516, 516, 0, 10, 20⟩,
  ⟨517, 1, 10, 10, 30⟩,
  ⟨517, 4, 10, 10, 30⟩,
  ⟨517, 5, 10, 10, 40⟩,
  ⟨517, 512, 10, 10, 30⟩,
  ⟨517, 513, 10, 10, 40⟩,
  ⟨517, 516, 10, 10, 40⟩,
  ⟨517, 517, 0, 10, 30⟩,
  ⟨518, 2, 10, 10, 30⟩,
  ⟨518, 4, 10, 10, 30⟩,
  ⟨518, 512, 10, 10, 30⟩,
  ⟨518, 514, 10, 10, 40⟩,
  ⟨518, 516, 10, 10, 40⟩,
  ⟨519, 1, 10, 10, 40⟩,
  ⟨519, 2, 10, 10, 40⟩,
  ⟨519, 4, 10, 10, 40⟩,
  ⟨519, 5, 10, 10, 60⟩,
  ⟨519, 512, 10, 10, 40⟩,
  ⟨519, 513, 10, 10, 60⟩,
  ⟨519, 514, 10, 10, 60⟩,
  ⟨519, 516, 10, 10, 60⟩,
  ⟨519, 517, 10, 10, 60⟩,
  ⟨520, 8, 10, 10, 20⟩,
  ⟨520, 512, 10, 10, 20⟩,
  ⟨520, 520, 0, 10, 20⟩,
  ⟨521, 1, 10, 10, 30⟩,
  ⟨521, 8, 10, 10, 30⟩,
  ⟨521, 9, 10, 10, 40⟩,
  ⟨521, 512, 10, 10, 30⟩,
  ⟨521, 513, 10, 10, 40⟩,
  ⟨521, 520, 10, 10, 40⟩,
  ⟨521, 521, 0, 10, 30⟩,
  ⟨522, 2, 10, 10, 30⟩,
  ⟨522, 8, 10, 10, 30⟩,
  ⟨522, 10, 10, 10, 40⟩,
  ⟨522, 512, 10, 10, 30⟩,
  ⟨522, 514, 10, 10, 40⟩,
  ⟨522, 520, 10, 10, 40⟩,
  ⟨522, 522, 0, 10, 30⟩,
  ⟨523, 1, 10, 10, 40⟩,
  ⟨523, 2, 10, 10, 40⟩,
  ⟨523, 8, 10, 8, 40⟩,
  ⟨523, 9, 10, 10, 60⟩,
  ⟨523, 10, 10, 10, 60⟩,
  ⟨523, 512, 10, 10, 40⟩,
  ⟨523, 513, 10, 10, 60⟩,
  ⟨523, 514, 10, 10, 60⟩,
  ⟨523, 520, 10, 10, 60⟩,
  ⟨523, 521, 10, 10, 60⟩,
  ⟨523, 522, 10, 10, 60⟩,
  ⟨524, 4, 10, 10, 30⟩,
  ⟨524, 8, 10, 10, 30⟩,
  ⟨524, 512, 10, 10, 30⟩,
  ⟨524, 516, 10, 10, 40⟩,
  ⟨524, 520, 10, 10, 40⟩,
  ⟨525, 1, 10, 8, 40⟩,
  ⟨525, 4, 10, 10, 40⟩,
  ⟨525, 5, 10, 10, 60⟩,
  ⟨525, 8, 10, 10, 40⟩,
  ⟨525, 9, 10, 10, 60⟩,
  ⟨525, 512, 10, 10, 40⟩,
  ⟨525, 513, 10, 10, 60⟩,
  ⟨525, 516, 10, 10, 60⟩,
  ⟨525, 517, 10, 10, 60⟩,
  ⟨525, 520, 10, 10, 60⟩,
  ⟨525, 521, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range512Keys : erdos1011PriceS10A5L5Range512Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range512Domain 512 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range512Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range512Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range512 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range512Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range512Keys erdos1011PriceS10A5L5Range512Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range512
