import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range581Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range581Table : List Erdos1011PriceWitness := [
  ⟨581, 1, 10, 8, 40⟩,
  ⟨581, 4, 10, 8, 38⟩,
  ⟨581, 5, 10, 10, 60⟩,
  ⟨581, 64, 10, 10, 40⟩,
  ⟨581, 68, 10, 10, 60⟩,
  ⟨581, 512, 8, 10, 40⟩,
  ⟨581, 513, 8, 10, 56⟩,
  ⟨581, 516, 8, 10, 58⟩,
  ⟨581, 517, 8, 10, 58⟩,
  ⟨581, 576, 8, 10, 54⟩,
  ⟨581, 580, 8, 10, 56⟩,
  ⟨582, 2, 10, 8, 40⟩,
  ⟨582, 4, 10, 10, 40⟩,
  ⟨582, 64, 10, 8, 38⟩,
  ⟨582, 66, 10, 10, 60⟩,
  ⟨582, 68, 10, 10, 60⟩,
  ⟨582, 512, 8, 10, 40⟩,
  ⟨582, 514, 8, 10, 56⟩,
  ⟨582, 516, 8, 10, 54⟩,
  ⟨582, 576, 8, 10, 58⟩,
  ⟨582, 578, 8, 10, 58⟩,
  ⟨582, 580, 8, 10, 56⟩,
  ⟨583, 1, 8, 8, 46⟩,
  ⟨583, 2, 8, 8, 46⟩,
  ⟨583, 4, 8, 8, 46⟩,
  ⟨583, 5, 8, 10, 72⟩,
  ⟨583, 64, 8, 8, 46⟩,
  ⟨583, 66, 8, 10, 72⟩,
  ⟨583, 68, 8, 8, 72⟩,
  ⟨583, 512, 8, 8, 46⟩,
  ⟨583, 513, 8, 10, 70⟩,
  ⟨583, 514, 8, 10, 70⟩,
  ⟨583, 516, 8, 10, 72⟩,
  ⟨583, 517, 8, 10, 80⟩,
  ⟨583, 576, 8, 10, 72⟩,
  ⟨583, 578, 8, 10, 80⟩,
  ⟨583, 580, 8, 10, 82⟩,
  ⟨584, 8, 10, 10, 30⟩,
  ⟨584, 64, 10, 10, 30⟩,
  ⟨584, 72, 10, 10, 40⟩,
  ⟨584, 512, 10, 10, 30⟩,
  ⟨584, 520, 8, 10, 40⟩,
  ⟨584, 576, 8, 10, 40⟩,
  ⟨584, 584, 0, 10, 30⟩,
  ⟨585, 1, 10, 10, 40⟩,
  ⟨585, 8, 10, 8, 40⟩,
  ⟨585, 9, 10, 10, 60⟩,
  ⟨585, 64, 10, 10, 40⟩,
  ⟨585, 72, 10, 10, 60⟩,
  ⟨585, 512, 10, 10, 40⟩,
  ⟨585, 513, 8, 10, 58⟩,
  ⟨585, 520, 8, 10, 60⟩,
  ⟨585, 521, 8, 10, 58⟩,
  ⟨585, 576, 8, 10, 58⟩,
  ⟨585, 584, 8, 10, 58⟩,
  ⟨586, 2, 10, 8, 38⟩,
  ⟨586, 8, 10, 8, 40⟩,
  ⟨586, 10, 10, 8, 60⟩,
  ⟨586, 64, 10, 8, 40⟩,
  ⟨586, 66, 10, 8, 60⟩,
  ⟨586, 72, 10, 8, 60⟩,
  ⟨586, 74, 10, 10, 60⟩,
  ⟨586, 512, 8, 10, 38⟩,
  ⟨586, 514, 8, 10, 56⟩,
  ⟨586, 520, 8, 10, 54⟩,
  ⟨586, 522, 8, 10, 56⟩,
  ⟨586, 576, 8, 10, 54⟩,
  ⟨586, 578, 8, 10, 56⟩,
  ⟨586, 584, 6, 10, 52⟩,
  ⟨586, 586, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range581Keys : erdos1011PriceS10A5L7Range581Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range581Domain 581 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range581Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range581Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range581 {R J : Nat}
    (hR : 581 ≤ R ∧ R < 587) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range581Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range581Keys erdos1011PriceS10A5L7Range581Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range581
