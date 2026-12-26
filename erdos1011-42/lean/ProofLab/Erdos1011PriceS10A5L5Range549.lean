import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range549Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range549Table : List Erdos1011PriceWitness := [
  ⟨549, 1, 10, 8, 40⟩,
  ⟨549, 4, 10, 8, 40⟩,
  ⟨549, 5, 10, 10, 60⟩,
  ⟨549, 32, 10, 10, 40⟩,
  ⟨549, 33, 10, 10, 60⟩,
  ⟨549, 36, 10, 10, 60⟩,
  ⟨549, 37, 10, 10, 60⟩,
  ⟨549, 512, 10, 10, 40⟩,
  ⟨549, 513, 10, 10, 60⟩,
  ⟨549, 516, 10, 10, 60⟩,
  ⟨549, 517, 10, 10, 60⟩,
  ⟨549, 544, 8, 10, 56⟩,
  ⟨549, 545, 8, 10, 56⟩,
  ⟨549, 548, 8, 10, 56⟩,
  ⟨549, 549, 0, 10, 40⟩,
  ⟨550, 2, 10, 10, 40⟩,
  ⟨550, 4, 10, 10, 40⟩,
  ⟨550, 32, 10, 10, 40⟩,
  ⟨550, 34, 10, 10, 60⟩,
  ⟨550, 36, 10, 10, 60⟩,
  ⟨550, 512, 10, 10, 40⟩,
  ⟨550, 514, 10, 10, 60⟩,
  ⟨550, 516, 10, 10, 60⟩,
  ⟨550, 544, 8, 10, 60⟩,
  ⟨550, 546, 8, 10, 58⟩,
  ⟨550, 548, 8, 10, 58⟩,
  ⟨551, 1, 10, 8, 50⟩,
  ⟨551, 2, 10, 10, 50⟩,
  ⟨551, 4, 10, 8, 50⟩,
  ⟨551, 5, 8, 10, 80⟩,
  ⟨551, 32, 10, 10, 50⟩,
  ⟨551, 33, 8, 10, 78⟩,
  ⟨551, 34, 8, 10, 76⟩,
  ⟨551, 36, 8, 10, 78⟩,
  ⟨551, 37, 8, 10, 86⟩,
  ⟨551, 512, 10, 10, 50⟩,
  ⟨551, 513, 8, 10, 78⟩,
  ⟨551, 514, 8, 10, 76⟩,
  ⟨551, 516, 8, 10, 78⟩,
  ⟨551, 517, 8, 10, 86⟩,
  ⟨551, 544, 8, 10, 76⟩,
  ⟨551, 545, 8, 10, 84⟩,
  ⟨551, 546, 8, 10, 82⟩,
  ⟨551, 548, 8, 10, 84⟩,
  ⟨551, 549, 8, 10, 76⟩,
  ⟨552, 8, 10, 10, 30⟩,
  ⟨552, 32, 10, 10, 30⟩,
  ⟨552, 40, 10, 10, 40⟩,
  ⟨552, 512, 10, 10, 30⟩,
  ⟨552, 520, 10, 10, 40⟩,
  ⟨552, 544, 8, 10, 40⟩,
  ⟨552, 552, 0, 10, 30⟩,
  ⟨553, 1, 10, 8, 40⟩,
  ⟨553, 8, 10, 8, 40⟩,
  ⟨553, 9, 10, 10, 60⟩,
  ⟨553, 32, 10, 10, 40⟩,
  ⟨553, 33, 10, 10, 60⟩,
  ⟨553, 40, 10, 10, 60⟩,
  ⟨553, 41, 10, 10, 60⟩,
  ⟨553, 512, 10, 10, 40⟩,
  ⟨553, 513, 10, 10, 60⟩,
  ⟨553, 520, 10, 10, 60⟩,
  ⟨553, 521, 10, 10, 60⟩,
  ⟨553, 544, 8, 10, 56⟩,
  ⟨553, 545, 8, 10, 56⟩,
  ⟨553, 552, 8, 10, 56⟩,
  ⟨553, 553, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range549Keys : erdos1011PriceS10A5L5Range549Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range549Domain 549 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range549Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range549Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range549 {R J : Nat}
    (hR : 549 ≤ R ∧ R < 554) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range549Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range549Keys erdos1011PriceS10A5L5Range549Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range549
