import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range967Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range967Table : List Erdos1011PriceWitness := [
  ⟨967, 1, 4, 4, 38⟩,
  ⟨967, 2, 4, 4, 38⟩,
  ⟨967, 4, 4, 4, 38⟩,
  ⟨967, 5, 4, 6, 60⟩,
  ⟨967, 64, 4, 4, 38⟩,
  ⟨967, 65, 4, 6, 60⟩,
  ⟨967, 66, 4, 6, 60⟩,
  ⟨967, 68, 4, 4, 60⟩,
  ⟨967, 69, 4, 6, 76⟩,
  ⟨967, 128, 4, 4, 38⟩,
  ⟨967, 129, 4, 6, 60⟩,
  ⟨967, 130, 4, 6, 60⟩,
  ⟨967, 132, 4, 6, 60⟩,
  ⟨967, 133, 4, 6, 78⟩,
  ⟨967, 256, 4, 4, 38⟩,
  ⟨967, 258, 4, 6, 60⟩,
  ⟨967, 260, 4, 6, 60⟩,
  ⟨967, 320, 4, 6, 60⟩,
  ⟨967, 322, 4, 6, 78⟩,
  ⟨967, 324, 4, 6, 76⟩,
  ⟨967, 512, 4, 4, 38⟩,
  ⟨967, 513, 4, 6, 60⟩,
  ⟨967, 514, 4, 6, 60⟩,
  ⟨967, 516, 4, 6, 60⟩,
  ⟨967, 517, 4, 6, 78⟩,
  ⟨967, 576, 4, 6, 60⟩,
  ⟨967, 577, 4, 6, 78⟩,
  ⟨967, 578, 4, 6, 78⟩,
  ⟨967, 580, 4, 6, 76⟩,
  ⟨967, 581, 4, 8, 88⟩,
  ⟨967, 640, 4, 6, 60⟩,
  ⟨967, 641, 4, 8, 78⟩,
  ⟨967, 642, 3, 8, 78⟩,
  ⟨967, 644, 4, 6, 78⟩,
  ⟨967, 645, 3, 8, 90⟩,
  ⟨967, 768, 4, 6, 60⟩,
  ⟨967, 770, 4, 8, 78⟩,
  ⟨967, 772, 4, 6, 78⟩,
  ⟨967, 832, 4, 6, 78⟩,
  ⟨967, 834, 3, 8, 90⟩,
  ⟨967, 836, 4, 8, 88⟩,
  ⟨968, 8, 8, 6, 38⟩,
  ⟨968, 64, 6, 6, 40⟩,
  ⟨968, 72, 6, 6, 58⟩,
  ⟨968, 128, 6, 8, 38⟩,
  ⟨968, 136, 6, 8, 58⟩,
  ⟨968, 256, 8, 6, 38⟩,
  ⟨968, 264, 6, 6, 60⟩,
  ⟨968, 320, 6, 8, 60⟩,
  ⟨968, 328, 6, 8, 68⟩,
  ⟨968, 512, 6, 8, 38⟩,
  ⟨968, 520, 6, 8, 58⟩,
  ⟨968, 576, 6, 8, 58⟩,
  ⟨968, 584, 6, 8, 66⟩,
  ⟨968, 640, 6, 8, 58⟩,
  ⟨968, 648, 6, 10, 68⟩,
  ⟨968, 768, 6, 8, 58⟩,
  ⟨968, 776, 6, 8, 68⟩,
  ⟨968, 832, 6, 8, 70⟩,
  ⟨968, 840, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range967Keys : erdos1011PriceS10A5L9Range967Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range967Domain 967 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range967Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range967Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range967 {R J : Nat}
    (hR : 967 ≤ R ∧ R < 969) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range967Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range967Keys erdos1011PriceS10A5L9Range967Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range967
