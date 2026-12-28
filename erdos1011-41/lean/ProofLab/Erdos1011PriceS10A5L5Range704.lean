import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range704Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range704Table : List Erdos1011PriceWitness := [
  ⟨704, 64, 10, 10, 30⟩,
  ⟨704, 128, 10, 10, 30⟩,
  ⟨704, 192, 10, 10, 40⟩,
  ⟨704, 512, 10, 10, 30⟩,
  ⟨704, 576, 10, 10, 40⟩,
  ⟨704, 640, 10, 10, 40⟩,
  ⟨704, 704, 0, 10, 30⟩,
  ⟨705, 1, 10, 8, 38⟩,
  ⟨705, 64, 10, 10, 40⟩,
  ⟨705, 65, 10, 10, 60⟩,
  ⟨705, 128, 10, 10, 40⟩,
  ⟨705, 129, 10, 10, 60⟩,
  ⟨705, 192, 8, 10, 58⟩,
  ⟨705, 193, 8, 10, 60⟩,
  ⟨705, 512, 10, 10, 40⟩,
  ⟨705, 513, 10, 10, 60⟩,
  ⟨705, 576, 8, 10, 58⟩,
  ⟨705, 577, 8, 10, 60⟩,
  ⟨705, 640, 8, 10, 58⟩,
  ⟨705, 641, 8, 10, 60⟩,
  ⟨705, 704, 6, 10, 52⟩,
  ⟨705, 705, 0, 10, 40⟩,
  ⟨706, 2, 10, 8, 38⟩,
  ⟨706, 64, 10, 10, 40⟩,
  ⟨706, 66, 10, 10, 60⟩,
  ⟨706, 128, 10, 10, 40⟩,
  ⟨706, 130, 10, 10, 60⟩,
  ⟨706, 192, 8, 10, 58⟩,
  ⟨706, 194, 8, 10, 60⟩,
  ⟨706, 512, 10, 10, 40⟩,
  ⟨706, 514, 10, 10, 60⟩,
  ⟨706, 576, 8, 10, 58⟩,
  ⟨706, 578, 8, 10, 60⟩,
  ⟨706, 640, 8, 10, 58⟩,
  ⟨706, 642, 8, 10, 60⟩,
  ⟨706, 704, 6, 10, 52⟩,
  ⟨706, 706, 0, 10, 40⟩,
  ⟨707, 1, 8, 8, 46⟩,
  ⟨707, 2, 8, 8, 46⟩,
  ⟨707, 64, 8, 8, 46⟩,
  ⟨707, 65, 8, 10, 72⟩,
  ⟨707, 66, 8, 10, 72⟩,
  ⟨707, 128, 8, 8, 46⟩,
  ⟨707, 129, 8, 10, 72⟩,
  ⟨707, 130, 8, 10, 72⟩,
  ⟨707, 192, 8, 10, 70⟩,
  ⟨707, 193, 8, 10, 80⟩,
  ⟨707, 194, 8, 10, 80⟩,
  ⟨707, 512, 8, 8, 46⟩,
  ⟨707, 513, 8, 10, 72⟩,
  ⟨707, 514, 8, 10, 72⟩,
  ⟨707, 576, 8, 10, 70⟩,
  ⟨707, 577, 8, 10, 80⟩,
  ⟨707, 578, 8, 10, 80⟩,
  ⟨707, 640, 8, 10, 70⟩,
  ⟨707, 641, 8, 10, 80⟩,
  ⟨707, 642, 8, 10, 80⟩,
  ⟨707, 704, 6, 10, 74⟩,
  ⟨707, 705, 6, 10, 68⟩,
  ⟨707, 706, 6, 10, 68⟩,
  ⟨708, 4, 10, 8, 38⟩,
  ⟨708, 64, 10, 10, 40⟩,
  ⟨708, 68, 10, 10, 60⟩,
  ⟨708, 128, 10, 10, 40⟩,
  ⟨708, 132, 10, 10, 60⟩,
  ⟨708, 192, 8, 10, 58⟩,
  ⟨708, 196, 8, 10, 60⟩,
  ⟨708, 512, 10, 10, 40⟩,
  ⟨708, 516, 10, 10, 60⟩,
  ⟨708, 576, 8, 10, 58⟩,
  ⟨708, 580, 8, 10, 60⟩,
  ⟨708, 640, 8, 10, 58⟩,
  ⟨708, 644, 8, 10, 60⟩,
  ⟨708, 704, 6, 10, 52⟩,
  ⟨708, 708, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range704Keys : erdos1011PriceS10A5L5Range704Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range704Domain 704 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range704Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range704Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range704 {R J : Nat}
    (hR : 704 ≤ R ∧ R < 709) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range704Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range704Keys erdos1011PriceS10A5L5Range704Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range704
